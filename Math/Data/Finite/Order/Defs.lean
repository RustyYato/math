module

public import Math.Data.Finite.Defs
public import Math.Order.Defs

import Math.Data.Finite.Collect.Defs

namespace Math

public def max_on [Fintype ι]
  [Max α] [LE α] [LT α] [IsSupSemilattice α]
  [Bot α] [IsLawfulBot α]
  (f: ι -> α) : α := Fintype.fold (fun i => (f i ⊔ ·)) (by
    intro i j a; rw [←max_assoc, max_comm (f i), max_assoc]) ⊥

public def min_on [Fintype ι]
  [Min α] [LE α] [LT α] [IsInfSemilattice α]
  [Top α] [IsLawfulTop α]
  (f: ι -> α) : α :=
  max_on (α := αᵒᵖ) f

prefix:100 "⨆₀ " => max_on
prefix:100 "⨅₀ " => min_on

section Syntax

open Lean
open TSyntax.Compat

macro "⨆₀ " xs:explicitBinders ", " b:term:60 : term => expandExplicitBinders ``max_on xs b
macro "⨅₀ " xs:explicitBinders ", " b:term:60 : term => expandExplicitBinders ``min_on xs b

@[app_unexpander max_on] public meta def unexpand_max_on : Lean.PrettyPrinter.Unexpander
  | `($(_) fun $x:ident => ⨆₀ $xs:binderIdent*, $b) => `(⨆₀ $x:ident $xs:binderIdent*, $b)
  | `($(_) fun $x:ident => $b)                     => `(⨆₀ $x:ident, $b)
  | `($(_) fun ($x:ident : $t) => $b)              => `(⨆₀ ($x:ident : $t), $b)
  | _                                              => throw ()

@[app_unexpander min_on] public meta def unexpand_min_on : Lean.PrettyPrinter.Unexpander
  | `($(_) fun $x:ident => ⨅₀ $xs:binderIdent*, $b) => `(⨅₀ $x:ident $xs:binderIdent*, $b)
  | `($(_) fun $x:ident => $b)                     => `(⨅₀ $x:ident, $b)
  | `($(_) fun ($x:ident : $t) => $b)              => `(⨅₀ ($x:ident : $t), $b)
  | _                                              => throw ()

end Syntax

section Max

variable {ι ι' α: Type*}
  [Max α] [LE α] [LT α] [IsSupSemilattice α] [Bot α] [IsLawfulBot α]

public theorem max_on_bij {ft: Fintype ι} [ft': Fintype ι'] (f: ι -> α) (bij: Bijection ι' ι) : ⨆₀i: ι, f i = ⨆₀i: ι', f (bij i) := by
  unfold max_on; rw [Fintype.fold_bij (bij := bij)]

public theorem max_on_eqv {ft: Fintype ι} [ft': Fintype ι'] (f: ι -> α) (eqv: ι' ≃ ι) : ⨆₀i: ι, f i = ⨆₀i: ι', f (eqv i) := by
  unfold max_on; rw [Fintype.fold_eqv (eqv := eqv)]
  congr; ext i a; dsimp; rw [Equiv.symm_apply]

public theorem max_on_empty {ft: Fintype ι} [IsEmpty ι] (f: ι -> α) : ⨆₀i: ι, f i = ⊥ := by
  unfold max_on; rw [Fintype.fold_eqv (eqv := Equiv.empty _ (Fin 0)), Fintype.fold_zero]

public theorem max_on_zero (f: Fin 0 -> α) : ⨆₀i, f i = ⊥ := by
  apply max_on_empty

public theorem max_on_succ (f: Fin (n + 1) -> α) : ⨆₀i: Fin (n + 1), f i = f 0 ⊔ ⨆₀i: Fin n, f i.succ := by
  unfold max_on; rw [Fintype.fold_succ]

public theorem max_on_succ_last (f: Fin (n + 1) -> α) : ⨆₀i: Fin (n + 1), f i = f (.last _) ⊔ ⨆₀i: Fin n, f i.castSucc := by
  unfold max_on; rw [Fintype.fold_succ_last]

public theorem max_on_option [ft: Fintype ι] (f: Option ι -> α) :
  ⨆₀i, f i = f .none ⊔ ⨆₀i, f (.some i) := by
  induction ft.toBijection using Squash.ind with | _ bij =>
  rw [max_on_bij (bij := bij),
    max_on_bij (bij := Bijection.congr_option bij),
    max_on_eqv (eqv := Equiv.fin_succ)
  ]
  unfold max_on
  rw [Fintype.fold_succ]; rfl

theorem max_on_finSum
  (n m: ℕ) (f: Fin n ⊕ Fin m -> α) :
  ⨆₀i, f (Equiv.finSum n m i) = (⨆₀i, f (.inl i)) ⊔ ⨆₀i, f (.inr i) := by
  induction m with
  | zero =>
    rw [max_on_zero, max_bot]
    congr; ext i; dsimp
    rw [Equiv.apply_finSum, dite_eq_left]; rfl
  | succ m ih =>
    let eqv : Fin (n + (m + 1)) ≃ Option (Fin (n + m)) :=
      Equiv.fin_castSucc
    rw [max_on_succ_last, max_comm (f _), ←max_assoc (α := α), max_on_eqv (eqv := eqv.symm)]
    rw [max_on_option, max_comm]
    congr
    let f' : Fin n ⊕ Fin m -> α
    | .inl x => f (.inl x)
    | .inr x => f (.inr x.castSucc)
    change _ = (⨆₀i, f' (.inl i)) ⊔ ⨆₀i, f' (.inr i)
    rw [←ih]
    congr; ext i; simp [eqv]
    simp [Equiv.apply_finSum]
    split <;> simp [f']
    simp [eqv, Equiv.apply_finSum]
    rw [dite_eq_right]; rfl
    apply Nat.not_lt_of_le
    apply Nat.le_add_right

public theorem max_on_tsum
  {ft: Fintype (ι₀ ⊕ ι₁)} [ft₀: Fintype ι₀] [ft₁: Fintype ι₁] (f: ι₀ ⊕ ι₁ -> α) : ⨆₀i, f i = (⨆₀i, f (.inl i)) ⊔ ⨆₀i, f (.inr i) := by
  induction Fintype.toBijection ι₀ using Squash.ind with | _ f₀ =>
  induction Fintype.toBijection ι₁ using Squash.ind with | _ f₁ =>
  let bij := (Bijection.congr_sum f₀ f₁)
    |>.comp (Equiv.finSum (Fintype.card ι₀) (Fintype.card ι₁)).toBijection
  rw [max_on_bij (bij := bij), max_on_bij (bij := f₀), max_on_bij (bij := f₁)]
  apply max_on_finSum
    (n := Fintype.card ι₀) (m := Fintype.card ι₁)
    (fun i => f (Bijection.congr_sum f₀ f₁ i))

theorem fin_le_max_on (f: Fin n -> α) (i: Fin n) : f i ≤ ⨆₀i, f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [max_on_succ]
    cases i using Fin.cases with
    | zero => apply left_le_max
    | succ i =>
      apply le_trans _ (right_le_max _ _)
      apply ih (fun i => f i.succ)

public theorem le_max_on [Fintype ι] (f: ι -> α) (i: ι) : f i ≤ ⨆₀i, f i := by
  induction Fintype.toBijection ι using Squash.ind with | _ bij =>
  rw [max_on_bij (bij := bij)]
  obtain ⟨i, rfl⟩ := bij.surj i
  apply fin_le_max_on (f := fun i => f (bij i))

end Max

section Min

variable {ι ι' α: Type*}
  [Min α] [LE α] [LT α] [IsInfSemilattice α] [Top α] [IsLawfulTop α]

public theorem min_on_bij {ft: Fintype ι} [ft': Fintype ι'] (f: ι -> α) (bij: Bijection ι' ι) : ⨅₀i: ι, f i = ⨅₀i: ι', f (bij i) :=
  max_on_bij (α := αᵒᵖ) _ _

public theorem min_on_eqv {ft: Fintype ι} [ft': Fintype ι'] (f: ι -> α) (eqv: ι' ≃ ι) : ⨅₀i: ι, f i = ⨅₀i: ι', f (eqv i) :=
  max_on_eqv (α := αᵒᵖ) _ _

public theorem min_on_empty {ft: Fintype ι} [IsEmpty ι] (f: ι -> α) : ⨅₀i: ι, f i = ⊤ :=
  max_on_empty (α := αᵒᵖ) _

public theorem min_on_zero (f: Fin 0 -> α) : ⨅₀i, f i = ⊤ := by
  apply min_on_empty

public theorem min_on_succ (f: Fin (n + 1) -> α) : ⨅₀i: Fin (n + 1), f i = f 0 ⊓ ⨅₀i: Fin n, f i.succ :=
  max_on_succ (α := αᵒᵖ) _

public theorem min_on_succ_last (f: Fin (n + 1) -> α) : ⨅₀i: Fin (n + 1), f i = f (.last _) ⊓ ⨅₀i: Fin n, f i.castSucc :=
  max_on_succ_last (α := αᵒᵖ) _

public theorem min_on_option [ft: Fintype ι] (f: Option ι -> α) :
  ⨅₀i, f i = f .none ⊓ ⨅₀i, f (.some i) :=
  max_on_option (α := αᵒᵖ) _

public theorem min_on_tsum
  {ft: Fintype (ι₀ ⊕ ι₁)} [ft₀: Fintype ι₀] [ft₁: Fintype ι₁] (f: ι₀ ⊕ ι₁ -> α) : ⨅₀i, f i = (⨅₀i, f (.inl i)) ⊓ ⨅₀i, f (.inr i) :=
  max_on_tsum (α := αᵒᵖ) _

public theorem min_on_le [Fintype ι] (f: ι -> α) (i: ι) : ⨅₀i, f i ≤ f i :=
  le_max_on (α := αᵒᵖ) _ _

end Min

namespace Infinite

public instance : Infinite ℕ where
  notFinite h := by
    rw [finite_iff_nonempty_fintype] at h
    obtain ⟨h⟩ := h
    let max := ⨆₀i: ℕ, i
    have : max + 1 ≤ max := le_max_on id (max + 1)
    nomatch Nat.not_lt_of_le this (Nat.lt_succ_self _)

public instance : Infinite ℤ :=
  Infinite.of_surj {
    toFun := Int.natAbs
    surjective n := by exists n
  }

end Infinite
