"""Liga um executável de novo com os objetos em ordens embaralhadas: `NOME_1`, `NOME_2`, … na pasta dada.

  python -I scripts/religa.py nichos 3 PASTA

O mesmo código pode variar até 25% em laços curtos só pela posição em que ficou no executável. Uma vitória só vale se aparece em
todas as ordens. Só para Windows, onde o Lake deixa a lista de objetos num arquivo `.rsp`.
"""
import pathlib
import random
import re
import subprocess
import sys

nome, n, pasta = sys.argv[1], int(sys.argv[2]), pathlib.Path(sys.argv[3])
BIN = pathlib.Path(__file__).resolve().parent.parent / ".lake/build/bin"
clang = re.search(r"\.> (\S+clang\.exe) ", (BIN / f"{nome}.exe.trace").read_text(encoding="utf8")).group(1).replace("\\\\", "\\")
linhas = (BIN / f"{nome}.exe.rsp").read_text(encoding="utf8").splitlines()
objetos = [i for i, li in enumerate(linhas) if li.rstrip('"').endswith(".c.o.noexport")]
for k in range(1, n + 1):
    sorteio = [linhas[i] for i in objetos]
    random.Random(k).shuffle(sorteio)
    nova = list(linhas)
    for i, li in zip(objetos, sorteio):
        nova[i] = li
    rsp = pasta / f"{nome}_{k}.rsp"
    rsp.write_text("\n".join(nova) + "\n", encoding="utf8")
    subprocess.run([clang, "-o", str(pasta / f"{nome}_{k}.exe"), f"@{rsp}"], check=True)
    print(f"{nome}_{k}.exe: {len(objetos)} objetos", flush=True)
