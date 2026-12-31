module

import Math.Data.Finite.Defs

namespace Math.FiniteEncodable

public inductive Selection (f: Fin n -> ℕ) where
| has_ne
| all_eq (card: ℕ) (hf: ∀i, f i = card)

public def Selection.select (f: Fin n -> ℕ) : Selection f :=
  match n with
  | 0 => .all_eq 0 nofun
  | n + 1 =>
    let card := f 0
    if hf:∀i: Fin n, f i.succ = card then
      .all_eq card <| by
        intro i; cases i using Fin.cases
        rfl; apply hf
    else
      .has_ne

end FiniteEncodable
