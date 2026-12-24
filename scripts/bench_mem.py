"""Mede a memória de um processo enquanto ele faz uma consulta, para `bench.py run --memoria`.

Serve também sozinho, para qualquer programa que siga o protocolo abaixo:

  python -I scripts/bench_mem.py [--alocador padrao] PROGRAMA [ARGUMENTOS]

**O que conta:** a memória residente, isto é, as páginas do processo que estão na memória física (`WorkingSetSize` no
Windows, `VmRSS` no Linux). Entra tudo: os dados, o que o alocador ainda não devolveu e o próprio programa. A memória só
reservada, que nunca foi escrita, não entra.

**O alocador.** Os dois lados guardam a memória solta por um tempo antes de devolvê-la ao sistema. Com isso, o lixo da
carga dos dados esconde o que a consulta gasta: ela o reaproveita, e a memória não cresce. Por isso a medição pede a
devolução imediata (`DEVOLVE`), e a memória residente fica perto da que está em uso de fato. Com `--alocador padrao`, vale
a configuração de fábrica: o que o processo ocupa na prática, sem separar o que é lixo.

**Protocolo.** Com `API_BENCH_MEM=1` no ambiente, o programa:
1. carrega os dados, escreve `pronto;NOME;PID` e espera uma linha na entrada;
2. faz a consulta uma vez, escreve `fim;NOME;LINHAS;SOMA` com o resultado ainda vivo e espera outra linha;
3. solta o resultado e termina.
Cada processo mede uma consulta só: o que uma deixa no alocador mudaria a seguinte. No polars, também um modo só, o de
`API_BENCH_MODO` (veja `bench_modos.py`).

**O pico** é o maior valor visto entre `pronto` e `fim`, lido sem pausa. O sistema operacional também guarda o pico de
cada processo, que não perde nada, mas no Windows ele não volta atrás: se a consulta passar do pico da carga, vale o do
sistema; se não, vale a amostragem. No Linux, o pico é zerado em `pronto`, e o do sistema vale sempre.
"""
import ctypes
import os
import pathlib
import subprocess
import sys
import threading
import time
from typing import NamedTuple

# O Tabulean usa o mimalloc em todo sistema, e o polars, no Windows; nos outros, o polars usa o jemalloc.
DEVOLVE = {"MIMALLOC_PURGE_DELAY": "0", "_RJEM_MALLOC_CONF": "dirty_decay_ms:0,muzzy_decay_ms:0"}
ESPERA = 0.3   # segundos entre `pronto` e a leitura da memória de antes: os alocadores devolvem páginas com atraso


class Memoria(NamedTuple):
    antes: int      # com os dados carregados, em bytes
    pico: int       # durante a consulta
    depois: int     # com o resultado ainda vivo
    linhas: int
    soma: float
    exato: bool     # o pico é o do sistema operacional, e não o da amostragem
    leituras: int   # quantas vezes a memória foi lida durante a consulta


if os.name == "nt":
    from ctypes import wintypes

    class Contadores(ctypes.Structure):   # PROCESS_MEMORY_COUNTERS
        _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD)] + [(nm, ctypes.c_size_t) for nm in (
            "PeakWorkingSetSize", "WorkingSetSize", "QuotaPeakPagedPoolUsage", "QuotaPagedPoolUsage",
            "QuotaPeakNonPagedPoolUsage", "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage")]

    K32 = ctypes.WinDLL("kernel32", use_last_error=True)
    K32.OpenProcess.argtypes, K32.OpenProcess.restype = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD], wintypes.HANDLE
    K32.CloseHandle.argtypes = [wintypes.HANDLE]
    K32.K32GetProcessMemoryInfo.argtypes = [wintypes.HANDLE, ctypes.POINTER(Contadores), wintypes.DWORD]

    class Processo:
        def __init__(self, pid):
            self.h = K32.OpenProcess(0x1000, False, pid)   # PROCESS_QUERY_LIMITED_INFORMATION
            if not self.h:
                raise ctypes.WinError(ctypes.get_last_error())
            self.c = Contadores(cb=ctypes.sizeof(Contadores))

        def le(self):
            """(residente agora, pico do sistema), em bytes."""
            if not K32.K32GetProcessMemoryInfo(self.h, ctypes.byref(self.c), self.c.cb):
                raise ctypes.WinError(ctypes.get_last_error())
            return self.c.WorkingSetSize, self.c.PeakWorkingSetSize

        def zera_pico(self):
            pass   # o Windows não tem como

        def fecha(self):
            K32.CloseHandle(self.h)
else:
    class Processo:
        def __init__(self, pid):
            self.pasta = pathlib.Path(f"/proc/{pid}")
            self.f = open(self.pasta / "status", "rb", buffering=0)

        def le(self):
            self.f.seek(0)
            campos = dict(li.split(b":", 1) for li in self.f.read().splitlines() if b":" in li)
            return tuple(int(campos[k].split()[0]) * 1024 for k in (b"VmRSS", b"VmHWM"))

        def zera_pico(self):
            try:
                (self.pasta / "clear_refs").write_text("5")
            except OSError:
                pass   # sem permissão, vale a regra do Windows

        def fecha(self):
            self.f.close()


def mede(cmd, env, devolve=True):
    """Roda `cmd`, que faz uma consulta, e devolve (nome, Memoria)."""
    p = subprocess.Popen(cmd, env={**os.environ, **(DEVOLVE if devolve else {}), **env, "API_BENCH_MEM": "1"}, stdin=subprocess.PIPE,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf8")
    erros = []
    le_erros = threading.Thread(target=lambda: erros.append(p.stderr.read()), daemon=True)
    le_erros.start()

    def falha(motivo):
        p.kill()
        le_erros.join(5)
        sys.exit(f"FALHOU ({motivo}): {' '.join(map(str, cmd))}\n{''.join(erros)}")

    def espera(palavra):
        for li in p.stdout:
            campos = li.rstrip("\n").split(";")
            if campos[0] == palavra:
                return campos
        return None

    def segue():
        p.stdin.write("\n")
        p.stdin.flush()

    pronto = espera("pronto") or falha("sem `pronto`")
    proc = Processo(int(pronto[2]))   # o do `python` de um venv não é o `p`, no Windows
    time.sleep(ESPERA)
    proc.zera_pico()
    antes, so_antes = proc.le()
    pico, leituras, fim = antes, 0, []
    le_fim = threading.Thread(target=lambda: fim.append(espera("fim")), daemon=True)
    le_fim.start()
    segue()
    while le_fim.is_alive():
        try:
            pico = max(pico, proc.le()[0])
        except (OSError, KeyError):
            break   # o processo acabou antes do `fim`
        leituras += 1
    le_fim.join()
    if not fim or not fim[0]:
        falha("sem `fim`")
    depois, so_depois = proc.le()
    pico, exato = max(pico, depois), so_depois > so_antes
    if exato:
        pico = max(pico, so_depois)
    segue()
    if espera("pronto"):
        falha("mais de uma consulta no mesmo processo")
    p.stdin.close()
    proc.fecha()
    if p.wait():
        falha(f"código {p.returncode}")
    _, nome, linhas, soma = fim[0]
    return nome, Memoria(antes, pico, depois, int(linhas), float(soma), exato, leituras)


def faz(nome, f, resumo):
    """O lado do programa medido, em Python."""
    print(f"pronto;{nome};{os.getpid()}", flush=True)
    sys.stdin.readline()
    x = f()
    r = resumo(x)
    print(f"fim;{nome};{r[0]};{r[1]}", flush=True)
    sys.stdin.readline()
    del x


# alocações de tamanho conhecido: conferem o método. O lado do Tabulean está em `Tests/ApiBench/Calibra.lean`.
CALIBRA = {   # nome -> o que faz, e quanto o pico e o fim passam do que havia antes, em MB
    "cal_fica": ("Fica com 400 MB", 400, 400),
    "cal_temp": ("Usa 300 MB, solta, e fica com outros 200 MB", 500, 200),
    "cal_lixo": ("Fica com 400 MB, depois de a carga usar e soltar 600 MB", 400, 400),
    "cal_curto": ("Usa 20 MB, solta, e fica com outros 10 MB", 30, 10),
}


def consultas(Consulta):
    return {q: Consulta(f"{d}: pico +{p}, fim +{f}", "calibra", "calibra") for q, (d, p, f) in CALIBRA.items()}


def polars(pasta, tam, pedidas):
    import polars as pl

    def bloco(mb, v=1.0):
        return pl.repeat(v, mb * 125_000, eager=True, dtype=pl.Float64)

    def dois(a, b):
        x = bloco(a)
        y = bloco(b)
        del x
        return y

    def lixo():
        bloco(600)
        return lambda: bloco(400)

    casos = {"cal_fica": lambda: lambda: bloco(400), "cal_temp": lambda: lambda: dois(300, 200), "cal_lixo": lixo,
             "cal_curto": lambda: lambda: dois(20, 10)}
    for q in pedidas:
        yield q, {"eager": casos[q]()}, lambda x: (x.len() * 8, 0)


if __name__ == "__main__":
    padrao = sys.argv[1:3] == ["--alocador", "padrao"]
    nome, m = mede(sys.argv[3 if padrao else 1:], {}, devolve=not padrao)
    print(f"{nome}: antes {m.antes / 1e6:.1f} MB, pico {m.pico / 1e6:.1f} (+{(m.pico - m.antes) / 1e6:.1f}), com o resultado "
          f"{m.depois / 1e6:.1f} (+{(m.depois - m.antes) / 1e6:.1f}); pico {'do sistema' if m.exato else 'por amostragem'}, "
          f"{m.leituras} leituras")
