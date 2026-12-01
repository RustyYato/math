module

public import Math.Data.ENat.Card
public import Math.Data.Cardinal.Order

import Math.Data.Embedding.Basic

namespace Math

public def ENat.toCardinal : ENat ↪o Cardinal :=
  let f: ENat →o Cardinal := {
    toFun
    | (n: ℕ) => Cardinal.type (Fin n)
    | .inf => Cardinal.type ℕ
    map_rel_iff := by
      intro a b
      apply Iff.intro
      · intro h
        cases h
        cases a <;> dsimp
        apply le_refl
        apply Cardinal.type_le_type
        exact Embedding.fin_val _
        apply Cardinal.type_le_type
        exact Embedding.fin (by assumption)
      · cases b
        intro; apply le_top
        cases a with
        | natCast =>
        · intro; apply ENat.LE.le_natCast
          rename_i h; dsimp at h
          have ⟨h⟩ := Cardinal.type_le_type_iff.mp h
          exact Embedding.of_fin h
        | inf =>
          dsimp; intro h
          replace ⟨h⟩ := Cardinal.type_le_type_iff.mp h
          rename_i n; exfalso
          have := Embedding.of_fin ((Embedding.fin_val (n + 1)).trans h)
          exact Nat.not_lt_of_le this (Nat.lt_succ_self _)
  }
  {
    f with
    injective := Embedding.inj (Embedding.coe f)
  }
