# O que o Tabulean promete

Um arquivo por nível, de baixo para cima, e um por porta para fora. Cada arquivo tem estruturas, definições e enunciados de teoremas, e nenhuma prova. É gerado do código compilado: não edite aqui, e sim os modelos em [fonte/](fonte/). Como ler e o que olhar num PR: [Como auditar](../docs/como-auditar.md).

@indice

`impressoes.txt` tem uma linha por constante congelada, com a impressão digital da sua forma compilada. Ele só serve ao CI: pega a mudança que não aparece no texto.

## Três graus de garantia

- **Pelo tipo**: o programa que não cumpre não compila. Um `Fin n` é sempre menor que `n`; uma coluna de `n` linhas tem os bytes de `n` linhas.
- **Provado à parte**: um teorema. Quem usa precisa das hipóteses dele, que estão no enunciado.
- **Só testado**: nenhuma prova. Cada arquivo diz o que está neste caso, e [sem-contrato.md](sem-contrato.md) lista as operações.

## O que fica de fora

As versões rápidas (`Kern`, `Kern1`, `Kern2`, `KernOpt`, `Direct`, `PerGroup`, `WinKern`) não são congeladas. Cada uma carrega a prova de que dá o mesmo resultado que a definição, então trocá-la não muda o que é prometido.

O corpo de uma operação com teorema também fica de fora: o que se congela é a assinatura e o enunciado. Onde aparece "só a assinatura: o corpo não é congelado", a definição é um algoritmo grande de que um enunciado depende (o tamanho do arquivo gravado, por exemplo). Mudar um desses corpos não falha no CI, e o texto em volta diz o que isso quer dizer.
