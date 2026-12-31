# Nível 2: buffers

@modulos Tabulean.Buf Tabulean.Bitmap Tabulean.Utf8

Três formas de guardar `n` coisas em sequência: números de largura fixa (`Buf`), bits (`Bitmap`) e textos (`TextBuf`: as posições e os bytes, como no Arrow).

**Garantido pelo tipo**: um `Buf α n` tem exatamente os bytes de `n` valores, e só se lê uma posição menor que `n`.

**Não garantido pelo tipo**: um `TextBuf` pode ter posições fora de ordem ou bytes que não são UTF-8. Ler continua seguro: um texto inválido é consertado na leitura. Que os textos da biblioteca são bem formados é provado à parte, no [nível 4](4-coluna.md).

## Números

@def Buf Buf.get
@contrato Buf.ofFn := Buf.get_ofFn
@contrato Buf.gather := Buf.get_gather

## Bits

@def bit8 Bitmap Bitmap.get
@contrato Bitmap.ofFn := Bitmap.get_ofFn
@contrato Bitmap.gather := Bitmap.get_gather

## Textos

@def TextBuf TextFacts Utf8.Ascii TextBuf.start TextBuf.stop TextBuf.load Utf8.decode Utf8.lossyGo

## Definições de apoio

@apoio
