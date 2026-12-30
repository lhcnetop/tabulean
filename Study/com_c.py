"""Refaz um executável com `bits.h` incluído nos `.c` que o Lean gerou, em várias ordens de ligação. Só para medir: nada disto vai para a `main`.

  python -I Study/com_c.py NOME ORDENS PASTA RAIZ [--so-lib]

`--so-lib`: só os módulos da biblioteca (`Tabulean/`). É o que acontece com quem a usa como dependência: a opção de compilação vale para os
módulos do pacote que a declara, e o código `@[inline]`/`@[specialize]` é compilado no módulo de quem chama, sem ela.
"""
import concurrent.futures
import pathlib
import random
import re
import subprocess
import sys

nome, n, pasta, raiz = sys.argv[1], int(sys.argv[2]), pathlib.Path(sys.argv[3]), pathlib.Path(sys.argv[4])
so_lib = "--so-lib" in sys.argv
BIN = raiz / ".lake/build/bin"
IR = raiz / ".lake/build/ir"
H = pathlib.Path(__file__).with_name("bits.h")
clang = re.search(r"\.> (\S+clang\.exe) ", (BIN / f"{nome}.exe.trace").read_text(encoding="utf8")).group(1).replace("\\\\", "\\")
sysroot = str(pathlib.Path(clang).parents[1])
OPCOES = (f"-I {sysroot}\\include -fstack-clash-protection -ffp-contract=off -mno-incremental-linker-compatible -fdata-sections -ffunction-sections "
          f"-Wno-unused-command-line-argument --sysroot {sysroot} -nostdinc -isystem {sysroot}/include/clang -O3 -DNDEBUG").split()
pasta.mkdir(parents=True, exist_ok=True)
(pasta / "obj").mkdir(exist_ok=True)
linhas = (BIN / f"{nome}.exe.rsp").read_text(encoding="utf8").splitlines()
objetos = [i for i, li in enumerate(linhas) if li.rstrip('"').endswith(".c.o.noexport")]


def refaz(i):
    o = pathlib.Path(linhas[i].strip('"').replace("\\\\", "\\"))
    rel = o.relative_to(IR.resolve())
    c = o.with_name(o.name.removesuffix(".o.noexport"))
    if (so_lib and rel.parts[0] != "Tabulean") or not re.search(r"lean_float_(of|to)_bits", c.read_text(encoding="utf8")):
        return i, None
    novo = pasta / "obj" / ("_".join(rel.parts))
    subprocess.run([clang, "-c", "-o", str(novo), str(c), "-include", str(H), *OPCOES], check=True)
    return i, novo


with concurrent.futures.ThreadPoolExecutor(8) as ex:
    feitos = [(i, o) for i, o in ex.map(refaz, objetos) if o]
for i, o in feitos:
    linhas[i] = '"' + str(o).replace("\\", "\\\\") + '"'
print(f"{len(feitos)} de {len(objetos)} objetos refeitos com bits.h")
for k in range(n + 1):
    sorteio = [linhas[i] for i in objetos]
    if k:
        random.Random(k).shuffle(sorteio)
    nova = list(linhas)
    for i, li in zip(objetos, sorteio):
        nova[i] = li
    rsp = pasta / f"{nome}_{k}.rsp"
    rsp.write_text("\n".join(nova) + "\n", encoding="utf8")
    subprocess.run([clang, "-o", str(pasta / f"{nome}_{k}.exe"), f"@{rsp}"], check=True)
