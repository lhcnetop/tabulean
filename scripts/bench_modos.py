"""Os modos em que `bench.py` roda cada consulta. A razão é o nosso mais rápido ÷ o mais rápido do polars. Os do polars:

- `eager`: os métodos do `DataFrame`, um passo por vez;
- `lazy`: a consulta inteira num só plano, `.lazy()` … `.collect(engine="in-memory")`;
- `streaming`: o mesmo plano, com `.collect(engine="streaming")`. No polars 2.2, é o que `.collect()` escolhe sozinho.

**A regra.** O tempo vai do pedido até o resultado inteiro pronto na memória, com todas as linhas e colunas. A soma que
confere o resultado fica **fora do tempo e fora do plano**, dos dois lados. Dentro do plano, o otimizador tiraria o que a soma
não usa: o `sort`, as outras colunas de um `filter`. Dentro do tempo, ela pesaria nas consultas de menos de 1 ms.

Cada consulta é escrita uma vez, como função dos frames: serve para `DataFrame` e para `LazyFrame`. Ao escrever uma, use a forma
mais rápida do polars: `top_k` em vez de `sort().head()`, só as colunas usadas, nada materializado no meio e nenhuma conversão que
o resultado não peça. Na dúvida, veja o plano: `bench.py explica`.

O Tabulean também roda em todos os modos públicos que servem à consulta, e vale o mais rápido (`medirModos`, em
`Tests/ApiBench/Comum.lean`): `eager`, os verbos do `DataFrame`; `lazy`, o plano, com `df.lazy` ou `scanParquet`; e `readWhere`, a
leitura que pula grupos de linhas. As mesmas regras valem para ele: a consulta e o resultado são os mesmos, e não há forma escrita só para
o benchmark. O `teto` é o tempo de um kernel interno que já faz a consulta numa passada. O usuário da API não o alcança, e ele não conta
como tempo do Tabulean: mostra quanto falta ligar.
"""
MODOS = ("eager", "lazy", "streaming")
MOTOR = {"lazy": "in-memory", "streaming": "streaming"}


def modos(consulta, *frames, plano=None):
    """modo -> função sem argumentos que faz a consulta. `frames` são os `DataFrame` já na memória.
    `plano` é a forma dos modos lazy e streaming, quando a mais rápida neles é outra."""
    def lazy(motor):
        def f():
            return (plano or consulta)(*(d.lazy() for d in frames)).collect(engine=motor)
        f.explica = lambda: (plano or consulta)(*(d.lazy() for d in frames)).explain(engine=motor)
        return f
    return {"eager": lambda: consulta(*frames), **{m: lazy(motor) for m, motor in MOTOR.items()}}


def do_arquivo(abre, colunas, consulta):
    """Uma consulta que começa no arquivo: `read_parquet` só das colunas usadas, e `scan_parquet` com tudo num plano só."""
    import polars as pl

    def lazy(motor):
        def f():
            return consulta(pl.scan_parquet(abre())).collect(engine=motor)
        f.explica = lambda: consulta(pl.scan_parquet(abre())).explain(engine=motor)
        return f
    return {"eager": lambda: consulta(pl.read_parquet(abre(), columns=colunas)), **{m: lazy(motor) for m, motor in MOTOR.items()}}


def leitura(abre, **opcoes):
    """Ler Parquet: `read_parquet`, e `scan_parquet` nos outros dois modos. `abre()` dá o arquivo, na memória."""
    import polars as pl

    def plano(motor):
        return lambda: pl.scan_parquet(abre()).select(opcoes.get("columns", pl.all())).collect(engine=motor)
    return {"eager": lambda: pl.read_parquet(abre(), **opcoes), **{m: plano(motor) for m, motor in MOTOR.items()}}


def gravacao(df, **opcoes):
    """Gravar Parquet na memória: `write_parquet`, e `sink_parquet` nos outros dois modos."""
    import io

    def eager():
        saida = io.BytesIO()
        df.write_parquet(saida, **opcoes)
        return saida

    def plano(motor):
        def f():
            saida = io.BytesIO()
            df.lazy().sink_parquet(saida, engine=motor, **opcoes)
            return saida
        return f
    return {"eager": eager, **{m: plano(motor) for m, motor in MOTOR.items()}}
