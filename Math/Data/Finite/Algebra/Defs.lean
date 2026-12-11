module

public import Math.Data.Finite.Defs
public import Math.Algebra.Monoid.Defs.Basic
public import Math.Data.Nat.Factorial
import Math.Data.Equiv.Basic

import Math.Algebra.Monoid.Defs.Lemmas
import Math.Data.Bijection.Basic
import Math.Data.Equiv.Fin.Basic

namespace Math

public def sum [Fintype ι] [Zero α] [Add α] [IsAddSemigroup α] [IsAddComm α] (f: ι -> α) : α :=
  Fintype.fold (fun i a => f i + a) (by intro a b c; rw [←add_assoc, add_comm (f a), add_assoc]) 0
public def prod [Fintype ι] [One α] [Mul α] [IsSemigroup α] [IsComm α] (f: ι -> α) : α := sum (α := AddOfMul α) f

section Syntax

open Lean
open TSyntax.Compat

macro "∑ " xs:explicitBinders ", " b:term:60 : term => expandExplicitBinders ``sum xs b
macro "∏ " xs:explicitBinders ", " b:term:60 : term => expandExplicitBinders ``prod xs b

@[app_unexpander sum] public meta def unexpand_sum : Lean.PrettyPrinter.Unexpander
  | `($(_) fun $x:ident => ∑ $xs:binderIdent*, $b) => `(∑ $x:ident $xs:binderIdent*, $b)
  | `($(_) fun $x:ident => $b)                     => `(∑ $x:ident, $b)
  | `($(_) fun ($x:ident : $t) => $b)              => `(∑ ($x:ident : $t), $b)
  | _                                              => throw ()

@[app_unexpander prod] public meta def unexpand_prod : Lean.PrettyPrinter.Unexpander
  | `($(_) fun $x:ident => ∏ $xs:binderIdent*, $b) => `(∏ $x:ident $xs:binderIdent*, $b)
  | `($(_) fun $x:ident => $b)                     => `(∏ $x:ident, $b)
  | `($(_) fun ($x:ident : $t) => $b)              => `(∏ ($x:ident : $t), $b)
  | _                                              => throw ()

end Syntax

section Sum

variable {ι ι': Type*} [Zero α] [Add α] [IsAddSemigroup α] [IsAddComm α]

public theorem sum_bij {ft: Fintype ι} [ft': Fintype ι'] (f: ι -> α) (bij: Bijection ι' ι) : ∑i: ι, f i = ∑i: ι', f (bij i) := by
  unfold sum; rw [Fintype.fold_bij (bij := bij)]

public theorem sum_eqv {ft: Fintype ι} [ft': Fintype ι'] (f: ι -> α) (eqv: ι' ≃ ι) : ∑i: ι, f i = ∑i: ι', f (eqv i) := by
  unfold sum; rw [Fintype.fold_eqv (eqv := eqv)]
  congr; ext i a; dsimp; rw [Equiv.symm_apply]

public theorem sum_empty {ft: Fintype ι} [IsEmpty ι] (f: ι -> α) : ∑i: ι, f i = 0 := by
  unfold sum; rw [Fintype.fold_eqv (eqv := Equiv.empty _ (Fin 0)), Fintype.fold_zero]

public theorem sum_zero (f: Fin 0 -> α) : ∑i, f i = 0 := by
  apply sum_empty

public theorem sum_succ (f: Fin (n + 1) -> α) : ∑i: Fin (n + 1), f i = f 0 + ∑i: Fin n, f i.succ := by
  unfold sum; rw [Fintype.fold_succ]

public theorem sum_succ_last (f: Fin (n + 1) -> α) : ∑i: Fin (n + 1), f i = f (.last _) + ∑i: Fin n, f i.castSucc := by
  unfold sum; rw [Fintype.fold_succ_last]

public theorem sum_eq_prod_mul_of_add {ft: Fintype ι} (f: ι -> α) : ∑i, f i = ∏i, MulOfAdd.mk (f i) := by rfl

public theorem sum_option [ft: Fintype ι] (f: Option ι -> α) :
  ∑i, f i = f .none + ∑i, f (.some i) := by
  induction ft.toBijection using Squash.ind with | _ bij =>
  rw [sum_bij (bij := bij),
    sum_bij (bij := Bijection.congr_option bij),
    sum_eqv (eqv := Equiv.fin_succ)
  ]
  unfold sum
  rw [Fintype.fold_succ]; rfl

theorem sum_finsum
  [IsLawfulZero α]
  (n m: ℕ) (f: Fin n ⊕ Fin m -> α) :
  ∑i, f (Equiv.finSum n m i) = (∑i, f (.inl i)) + ∑i, f (.inr i) := by
  induction m with
  | zero =>
    rw [sum_zero, add_zero (α := α)]
    congr; ext i; dsimp
    rw [Equiv.apply_finSum, dite_eq_left]; rfl
  | succ m ih =>
    let eqv : Fin (n + (m + 1)) ≃ Option (Fin (n + m)) :=
      Equiv.fin_castSucc
    rw [sum_succ_last, add_comm (f _), ←add_assoc (α := α), sum_eqv (eqv := eqv.symm)]
    rw [sum_option, add_comm]
    congr
    let f' : Fin n ⊕ Fin m -> α
    | .inl x => f (.inl x)
    | .inr x => f (.inr x.castSucc)
    change _ = (∑i, f' (.inl i)) + ∑i, f' (.inr i)
    rw [←ih]
    congr; ext i; simp [eqv]
    simp [Equiv.apply_finSum]
    split <;> simp [f']
    simp [eqv, Equiv.apply_finSum]
    rw [dite_eq_right]; rfl
    apply Nat.not_lt_of_le
    apply Nat.le_add_right

public theorem sum_tsum
  [IsLawfulZero α] {ft: Fintype (ι₀ ⊕ ι₁)} [ft₀: Fintype ι₀] [ft₁: Fintype ι₁] (f: ι₀ ⊕ ι₁ -> α) : ∑i, f i = (∑i, f (.inl i)) + ∑i, f (.inr i) := by
  induction Fintype.toBijection ι₀ using Squash.ind with | _ f₀ =>
  induction Fintype.toBijection ι₁ using Squash.ind with | _ f₁ =>
  let bij := (Bijection.congr_sum f₀ f₁)
    |>.comp (Equiv.finSum (Fintype.card ι₀) (Fintype.card ι₁)).toBijection
  rw [sum_bij (bij := bij), sum_bij (bij := f₀), sum_bij (bij := f₁)]
  apply sum_finsum
    (n := Fintype.card ι₀) (m := Fintype.card ι₁)
    (fun i => f (Bijection.congr_sum f₀ f₁ i))

public theorem fin_sum_add_sum [IsLawfulZero α] (n m k: ℕ) (h: n = m + k) (f: Fin n -> α) :
  ∑i, f i = (∑i: Fin m, f (i.castLE (by rw [h]; exact Nat.le_add_right m k))) + ∑i: Fin k, f ((i.natAdd m).cast h.symm) := by
  rw [
    sum_eqv f (Equiv.fin_cast h.symm),
    sum_eqv _ (Equiv.finSub m (m + k) (by
      exact Nat.le_add_right m k)).symm]
  rw [sum_tsum];
  rw [sum_eqv _ (Equiv.fin_cast (n := m + k - m) (m := k) (by
    rw [Nat.add_comm, Nat.add_sub_cancel])).symm]
  congr 2; ext i; congr 1; ext
  simp; rw [Nat.add_comm m i]; rfl

theorem fin_sum_pairwise
  [IsLawfulZero α]
  (f g: Fin n -> α) :
  (∑i, f i) + ∑i, g i = ∑i, f i + g i := by
  induction n with
  | zero => rw [sum_zero, sum_zero, sum_zero, add_zero]
  | succ n ih => rw [sum_succ, sum_succ, sum_succ, add_comm_add, ih]
public theorem sum_pairwise
  [IsLawfulZero α]
  {ft: Fintype ι} (f g: ι -> α) :
  (∑i, f i) + ∑i, g i = ∑i, f i + g i := by
  induction ft.toBijection using Squash.ind with | _ bij =>
  iterate 3 rw [sum_bij _ bij]
  apply fin_sum_pairwise

end Sum

section Prod

variable {ι ι': Type*} [One α] [Mul α] [IsSemigroup α] [IsComm α]

public theorem prod_bij {ft: Fintype ι} [ft': Fintype ι'] (f: ι -> α) (bij: Bijection ι' ι) : ∏i: ι, f i = ∏i: ι', f (bij i) :=
  sum_bij (α := AddOfMul α) f bij

public theorem prod_eqv {ft: Fintype ι} [ft': Fintype ι'] (f: ι -> α) (eqv: ι' ≃ ι) : ∏i: ι, f i = ∏i: ι', f (eqv i) :=
  sum_eqv (α := AddOfMul α) f eqv

public theorem prod_empty {ft: Fintype ι} [IsEmpty ι] (f: ι -> α) : ∏i: ι, f i = 1 :=
  sum_empty (α := AddOfMul α) f

public theorem prod_zero (f: Fin 0 -> α) : ∏i, f i = 1 :=
  sum_zero (α := AddOfMul α) f

public theorem prod_succ (f: Fin (n + 1) -> α) : ∏i: Fin (n + 1), f i = f 0 * ∏i: Fin n, f i.succ :=
  sum_succ (α := AddOfMul α) f

public theorem prod_succ_last (f: Fin (n + 1) -> α) : ∏i: Fin (n + 1), f i = f (.last _) * ∏i: Fin n, f i.castSucc :=
  sum_succ_last (α := AddOfMul α) f

public theorem prod_eq_sum_add_of_mul {ft: Fintype ι} (f: ι -> α) : ∏i, f i = ∑i, AddOfMul.mk (f i) := by rfl

public theorem prod_option [ft: Fintype ι] (f: Option ι -> α) :
  ∏i, f i = f .none * ∏i, f (.some i) :=
  sum_option (α := AddOfMul α) _

public theorem prod_tsum
[IsLawfulOne α] {ft: Fintype (ι₀ ⊕ ι₁)} [ft₀: Fintype ι₀] [ft₁: Fintype ι₁] (f: ι₀ ⊕ ι₁ -> α) : ∏i, f i = (∏i, f (.inl i)) * ∏i, f (.inr i) :=
  sum_tsum (α := AddOfMul α) _

theorem of_fin_prod_eq_zero [Zero α] [IsLawfulZeroMul α] [IsZeroNeOne α] [NoZeroDivisors α] {f: Fin n -> α} : ∏i, f i = 0 -> ∃i, f i = 0 := by
  induction n with
  | zero =>
    rw [prod_zero]
    intro h; nomatch zero_ne_one h.symm
  | succ n ih =>
    intro h
    rw [prod_succ] at h
    replace h := of_mul_eq_zero h
    rcases h with h | h
    exists 0
    have ⟨i, hi⟩ := ih h
    exists i.succ
public theorem of_prod_eq_zero [Fintype ι] [Zero α] [IsLawfulZeroMul α] [IsZeroNeOne α] [NoZeroDivisors α] {f: ι -> α} : ∏i, f i = 0 -> ∃i, f i = 0 := by
  induction Fintype.toBijection ι using Squash.ind with | _ bij =>
  rw [prod_bij (bij := bij)]
  intro h
  obtain ⟨i, hi⟩ := of_fin_prod_eq_zero h
  exists bij i
theorem fin_prod_eq_zero [Zero α] [IsLawfulZeroMul α] {f: Fin n -> α} {i: Fin n} (hi: f i = 0) : ∏i, f i = 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [prod_succ]
    cases i using Fin.cases with
    | zero => rw [hi, zero_mul]
    | succ i => rw [ih hi, mul_zero]
public theorem prod_eq_zero [Fintype ι] [Zero α] [IsLawfulZeroMul α] {f: ι -> α} {i: ι} (hi: f i = 0) : ∏i, f i = 0 := by
  induction Fintype.toBijection ι using Squash.ind with | _ bij =>
  rw [prod_bij (bij := bij)]
  obtain ⟨i, rfl⟩ := bij.surj i
  apply fin_prod_eq_zero
  assumption

public theorem prod_pairwise
  [IsLawfulOne α]
  {ft: Fintype ι} (f g: ι -> α) :
  (∏i, f i) * ∏i, g i = ∏i, f i * g i :=
  sum_pairwise (α := AddOfMul α) _ _

end Prod

theorem fin_sum_const [AddMonoidOps α] [IsAddMonoid α] [IsAddComm α] (a: α) : ∑_: Fin n, a = n • a := by
  induction n with
  | zero => rw [sum_empty, zero_nsmul]
  | succ n ih => rw [sum_succ, succ_nsmul_left, ih]

public theorem sum_const {ft: Fintype ι} [AddMonoidOps α] [IsAddMonoid α] [IsAddComm α] (a: α) : ∑_: ι, a = Fintype.card ι • a := by
  induction Fintype.toBijection ι using Squash.ind with | _ bij =>
  rw [sum_bij (bij := bij)]; apply fin_sum_const

public theorem sum_const' [AddMonoidOps α] [IsAddMonoid α] [IsAddComm α] {ft: Fintype ι} (f: ι -> α) (a: α) (hf: ∀i, f i = a) : ∑i, f i = Fintype.card ι • a := by
  rw [←sum_const a]
  congr; ext; apply hf

public theorem prod_const {ft: Fintype ι} [MonoidOps α] [IsMonoid α] [IsComm α] (a: α) : ∏_: ι, a = a ^ Fintype.card ι := by
  rw [prod_eq_sum_add_of_mul (f := fun _ => a)]
  apply sum_const (α := AddOfMul α)

public theorem prod_const' [MonoidOps α] [IsMonoid α] [IsComm α] {ft: Fintype ι} (f: ι -> α) (a: α) (hf: ∀i, f i = a) : ∏i, f i = a ^ Fintype.card ι := by
  rw [←prod_const a]
  congr; ext; apply hf

public theorem fact_eq_prod (n: ℕ) : n.fact = ∏i: Fin n, i.val + 1 := by
  induction n with
  | zero => rw [prod_zero]; rfl
  | succ n ih =>
    rw [prod_succ_last]; dsimp
    rw [←ih, mul_comm]; rfl

public theorem pown_eq_prod [MonoidOps α] [IsMonoid α] [IsComm α] (a: α) (n: ℕ) : a ^ n = ∏_: Fin n, a := by
  rw [prod_const]; rfl
