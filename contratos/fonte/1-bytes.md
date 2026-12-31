# Nível 1: bytes

@modulos Tabulean.Word

Ler e escrever inteiros de 1, 2, 4 e 8 bytes numa sequência de bytes. Tudo acima lê a memória por aqui.

**O que promete**: ler a posição que acabou de ser escrita devolve o valor escrito; ler outra posição devolve o que havia antes; escrever não muda o tamanho.

**Fora do alcance**: `i` é uma posição em palavras, não em bytes. Fora dos limites, ler dá zero e escrever não faz nada: não há acesso inválido.

## O que é

@def Word

## O que promete, por largura

Os três enunciados se repetem para cada largura. São eles que preenchem os campos de prova de `Word`.

@contrato W8.read W8.write := W8.read_write_self W8.read_write_ne
@contrato W16.read W16.write := W16.read_write_self W16.read_write_ne W16.size_write
@contrato W32.read W32.write := W32.read_write_self W32.read_write_ne W32.size_write
@contrato W64.read W64.write := W64.read_write_self W64.read_write_ne W64.size_write

## Definições de apoio

@apoio
