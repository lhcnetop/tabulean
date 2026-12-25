import Tabulean.Dyn.Json
import Tabulean.Dyn.Schema
import Tabulean.Dyn.Functions
import Tabulean.Dyn.Expr
import Tabulean.Dyn.Plan
import Tabulean.Dyn.Wire
import Tabulean.Dyn.Cases

/-! # O motor que executa planos em JSON

É o que o executável `tabulean-engine` e o pacote Python usam. Fica fora de `import Tabulean`: quem escreve em Lean não precisa dele. -/
