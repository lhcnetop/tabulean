"""Mostra em que funções do Tabulean uma consulta de `bench.py` gasta o tempo. Só no Windows.

  python -I scripts/bench_perfil.py PASTA CONSULTA[:modo] ... --dados tpch [--tamanho sf1] [--threads 1] [--segundos 2] [--json ARQUIVO]

É um perfil por amostragem, sem mudar o programa: `api-bench` repete a consulta, e este processo para as threads dele cerca de mil vezes por
segundo e anota em que função cada uma está. Quando ela não é do Tabulean (`memcpy`, o alocador, o Lean), anota também a função do
Tabulean mais perto na pilha.

- **Fração, e não tempo.** O tempo da consulta é o de `bench.py`; daqui saem as partes dele.
- A pilha é lida sem as tabelas de desempilhar: vale o primeiro endereço de retorno que cai numa função do Tabulean. Pode errar uma ou outra
  amostra, porque restos de chamadas antigas também ficam na pilha.
- O Lean junta funções pequenas na que as chama (`@[inline]`) e as especializa: o nome é o de quem ficou com o laço.
- Com mais de uma thread, as que esperam trabalho contam à parte, como `(parada)`.

**Protocolo.** Com `API_BENCH_PERFIL=SEGUNDOS`, `api-bench` carrega os dados, escreve `pronto;NOME;PID`, espera uma linha, repete a consulta, no
modo de `API_BENCH_MODO`, até passar desse tempo, e escreve `fim;NOME;REPETIÇÕES;MS_POR_REPETIÇÃO`.
"""
import argparse
import bisect
import collections
import ctypes
import json
import os
import pathlib
import re
import struct
import subprocess
import sys
import tempfile
import threading
import time
from ctypes import wintypes

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))   # com -I, a pasta do script fica fora
sys.dont_write_bytecode = True
import bench  # noqa: E402

K32 = ctypes.WinDLL("kernel32", use_last_error=True)
PSAPI = ctypes.WinDLL("psapi", use_last_error=True)
H, D, P = wintypes.HANDLE, wintypes.DWORD, ctypes.c_void_p
K32.OpenProcess.restype = K32.OpenThread.restype = K32.CreateToolhelp32Snapshot.restype = H
K32.OpenProcess.argtypes = K32.OpenThread.argtypes = [D, wintypes.BOOL, D]
K32.CreateToolhelp32Snapshot.argtypes = [D, D]
K32.SuspendThread.argtypes = K32.ResumeThread.argtypes = K32.CloseHandle.argtypes = [H]
K32.GetThreadContext.argtypes = [H, P]
K32.ReadProcessMemory.argtypes = [H, P, P, ctypes.c_size_t, P]
PSAPI.EnumProcessModules.argtypes = [H, P, D, P]
PSAPI.GetModuleFileNameExW.argtypes = [H, P, wintypes.LPWSTR, D]


class Thread32(ctypes.Structure):
    _fields_ = [("tam", D), ("uso", D), ("tid", D), ("pid", D), ("a", wintypes.LONG), ("b", wintypes.LONG), ("c", D)]


K32.Thread32First.argtypes = K32.Thread32Next.argtypes = [H, ctypes.POINTER(Thread32)]
PILHA = 4096   # bytes lidos do topo da pilha


def simbolos(arq):
    """[(endereço relativo, nome)] do executável: os símbolos COFF, ou, numa DLL, o que ela exporta."""
    b = pathlib.Path(arq).read_bytes()
    pe = struct.unpack_from("<I", b, 60)[0]
    n, _, ps, ns, oh = struct.unpack_from("<HIIIH", b, pe + 6)
    secs = [struct.unpack_from("<IIII", b, pe + 24 + oh + 40 * i + 8) for i in range(n)]
    saida = []
    if ns:
        textos, i = ps + ns * 18, 0
        while i < ns:
            nome, v, s, _, _, mais = struct.unpack_from("<8sIhHBB", b, ps + 18 * i)
            if nome[:4] == bytes(4):
                o = textos + struct.unpack("<I", nome[4:])[0]
                nome = b[o:b.index(0, o)]
            nome = nome.rstrip(b"\0").decode("latin1")
            if s > 0 and nome[:1] != "." and not nome.startswith("LBB"):
                saida.append((secs[s - 1][1] + v, nome))
            i += 1 + mais
    else:
        def pos(rva):
            return next(rva - va + cru for tam, va, tc, cru in secs if va <= rva < va + max(tam, tc))
        exporta = struct.unpack_from("<I", b, pe + 24 + 112)[0]
        if exporta:
            e = pos(exporta)
            quantos, fs, ns_, os_ = struct.unpack_from("<IIII", b, e + 24)
            for i in range(quantos):
                o = pos(struct.unpack_from("<I", b, pos(ns_) + 4 * i)[0])
                k = struct.unpack_from("<H", b, pos(os_) + 2 * i)[0]
                saida.append((struct.unpack_from("<I", b, pos(fs) + 4 * k)[0], b[o:b.index(0, o)].decode("latin1")))
    return sorted(saida)


def limpa(nome, partes=2):
    """`lp_tabulean_Tabulean_Buf_fillIx___at___00Tabulean_DType_ltK_spec__0` -> `Buf.fillIx @ DType.ltK`: a função e, depois de `@`, onde
    ela foi especializada."""
    nome = re.sub(r"^_?(lp_tabulean_|l_)", "", nome)
    nome = re.sub(r"_+(redArg|boxed|lam_+\d+|elam_+\d+|closed_+\d+|spec_+\d+)", "", nome)
    pedacos = [re.sub(r"_+", ".", x).removeprefix("00").removeprefix("Tabulean.").strip(".") for x in re.split(r"_+at_+", nome)]
    return " @ ".join(pedacos[:partes])


def nosso(nome):
    return "abulean" in nome


def junta(nome):
    """Junta pedaços? Com `--dono-da-junta`, quem conta é a função que pediu a junta, a seguinte na pilha."""
    return DONO_DA_JUNTA and ("Tabulean_Cat_" in nome or "Column_catT" in nome or "Column_cat_" in nome)


DONO_DA_JUNTA = False


class Modulos:
    def __init__(self, proc, exe):
        hs, falta = (ctypes.c_void_p * 512)(), D()
        PSAPI.EnumProcessModules(proc, hs, ctypes.sizeof(hs), ctypes.byref(falta))
        self.mods = []
        for h in hs[:falta.value // 8]:
            nome = ctypes.create_unicode_buffer(1024)
            PSAPI.GetModuleFileNameExW(proc, h, nome, 1024)
            tabela = simbolos(nome.value)
            self.mods.append((h, pathlib.Path(nome.value).name, [a for a, _ in tabela], [s for _, s in tabela]))
        self.mods.sort()
        self.bases = [m[0] for m in self.mods]
        self.exe = next(m for m in self.mods if m[1].lower() == exe.lower())
        self.fim = self.exe[0] + self.exe[2][-1]

    def nome(self, ip):
        k = bisect.bisect_right(self.bases, ip) - 1
        if k < 0:
            return "?"
        base, mod, ends, nomes = self.mods[k]
        i = bisect.bisect_right(ends, ip - base) - 1
        return (nomes[i] if i >= 0 else "?") if mod == self.exe[1] else f"{mod}!{nomes[i] if i >= 0 else '?'}"


def threads(pid):
    foto, t = K32.CreateToolhelp32Snapshot(4, 0), Thread32()
    t.tam, saida = ctypes.sizeof(t), []
    ok = K32.Thread32First(foto, ctypes.byref(t))
    while ok:
        if t.pid == pid:
            saida.append(t.tid)
        ok = K32.Thread32Next(foto, ctypes.byref(t))
    K32.CloseHandle(foto)
    return saida


def amostra(proc, h, ctx, pilha):
    """(endereço atual, bytes do topo da pilha) de uma thread, parada só durante a leitura."""
    if K32.SuspendThread(h) == 0xFFFFFFFF:
        return None
    try:
        struct.pack_into("<I", ctx, 0x30, 0x100001)   # CONTEXT_AMD64 | CONTEXT_CONTROL
        if not K32.GetThreadContext(h, ctypes.addressof(ctx)):
            return None
        rsp, rip = struct.unpack_from("<Q", ctx, 0x98)[0], struct.unpack_from("<Q", ctx, 0xF8)[0]
        for tam in (PILHA, 512, 64):   # perto do fundo da pilha, há menos para ler
            if K32.ReadProcessMemory(proc, rsp, pilha, tam, None):
                return rip, bytes(pilha[:tam])
        return rip, b""
    finally:
        K32.ResumeThread(h)


def perfila(cmd, env, exe):
    """(repetições, ms por repetição, Counter de (função, função do Tabulean mais perto))."""
    p = subprocess.Popen(cmd, env={**os.environ, **env}, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, encoding="utf8")
    linha = p.stdout.readline().strip()
    if not linha.startswith("pronto;"):
        sys.exit(f"FALHOU: {cmd}: {linha}")
    pid = int(linha.split(";")[2])
    proc = K32.OpenProcess(0x410, False, pid)
    mods, hs = Modulos(proc, exe), {}
    cru = (ctypes.c_char * (1232 + 16))()
    ctx = (ctypes.c_char * 1232).from_buffer(cru, -ctypes.addressof(cru) % 16)
    pilha, vistas, fim = (ctypes.c_char * PILHA)(), collections.Counter(), []
    leitor = threading.Thread(target=lambda: fim.append(p.stdout.readline().strip()))
    leitor.start()
    p.stdin.write("\n")
    p.stdin.flush()
    k = 0
    while not fim:
        if k % 100 == 0:
            for tid in threads(pid):
                hs.setdefault(tid, None)
                hs[tid] = hs[tid] or K32.OpenThread(0x4A, False, tid)
        k += 1
        for h in hs.values():
            x = amostra(proc, h, ctx, pilha) if h else None
            if x:
                vistas[x[0], x[1]] += 1
        time.sleep(0.0005)
    p.stdin.write("\n")
    p.stdin.flush()
    p.wait()
    conta = collections.Counter()
    for (rip, topo), n in vistas.items():
        folha = mods.nome(rip)
        dono = folha if nosso(folha) and not junta(folha) else None
        if not dono:
            for (x,) in struct.iter_unpack("<Q", topo[:len(topo) // 8 * 8]):
                if mods.exe[0] < x < mods.fim and nosso(s := mods.nome(x)) and "_initialize" not in s and not junta(s):
                    dono = s
                    break
        if DONO_DA_JUNTA and any(junta(mods.nome(x)) for x in [rip] + [y for (y,) in struct.iter_unpack("<Q", topo[:len(topo) // 8 * 8]) if mods.exe[0] < y < mods.fim][:6]):
            folha = "JUNTA " + folha
        conta[folha, dono or "?"] += n
    _, _, reps, ms = fim[0].split(";")
    return int(reps), float(ms), conta


PARADA = re.compile(r"!((Nt|Zw)(Wait|Remove|Delay|Read|Alert)|NtUserGetMessage|RtlSleepConditionVariable)")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("onde")
    p.add_argument("so", nargs="+", metavar="CONSULTA[:modo]")
    p.add_argument("--dados", default="taxi", choices=list(bench.DADOS))
    p.add_argument("--tamanho")
    p.add_argument("--threads", type=int, default=1)
    p.add_argument("--segundos", type=int, default=2)
    p.add_argument("--linhas", type=int, default=12, help="quantas funções mostrar de cada consulta")
    p.add_argument("--json")
    p.add_argument("--dono-da-junta", action="store_true", help="atribui a junta dos pedaços a quem a pediu")
    a = p.parse_args()
    global DONO_DA_JUNTA
    DONO_DA_JUNTA = a.dono_da_junta
    a.tamanho, a.reps, tudo = a.tamanho or bench.DADOS[a.dados][1][0], 1, []
    with tempfile.TemporaryDirectory() as tmp:
        nossos, _ = bench.argumentos(a, tmp)
        for alvo in a.so:
            q, _, modo = alvo.partition(":")
            env = {"API_BENCH_SO": q, "API_BENCH_MODO": modo or "eager", "API_BENCH_PERFIL": str(a.segundos), "LEAN_NUM_THREADS": str(a.threads)}
            reps, ms, conta = perfila([str(bench.EXE), *nossos, "1"], env, bench.EXE.name)
            paradas = sum(n for (f, _), n in conta.items() if PARADA.search(f))
            ativas = collections.Counter({k: n for k, n in conta.items() if not PARADA.search(k[0])})
            total = max(1, sum(ativas.values()))
            print(f"\n## {q} {modo or 'eager'}, {a.threads} thread(s): {ms:.2f} ms, {reps} repetições, {total} amostras; (parada) {paradas / (total + paradas):.0%}")
            por = collections.Counter()
            for (folha, dono), n in ativas.items():
                por[limpa(dono), "" if nosso(folha) else limpa(folha)] += n
            for (dono, folha), n in por.most_common(a.linhas):
                print(f"{n / total:6.1%}  {dono[:110]}{'  < ' + folha[:60] if folha else ''}")
            sys.stdout.flush()
            tudo.append({"consulta": q, "modo": modo or "eager", "threads": a.threads, "ms": ms, "reps": reps, "paradas": paradas,
                         "amostras": [[f, d, n] for (f, d), n in ativas.most_common()]})
            if a.json:
                pathlib.Path(a.json).write_text(json.dumps(tudo), encoding="utf8", newline="\n")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8")
    main()
