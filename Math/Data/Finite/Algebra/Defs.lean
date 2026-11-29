module

public import Math.Data.Finite.Defs
public import Math.Algebra.Monoid.Defs.Basic
import Math.Data.Equiv.Basic

import Math.Algebra.Monoid.Defs.Lemmas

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

public theorem sum_bij {ft: Fintype ι} {ft': Fintype ι'} (f: ι -> α) (bij: Bijection ι' ι) : ∑i: ι, f i = ∑i: ι', f (bij i) := by
  unfold sum; rw [Fintype.fold_bij (bij := bij)]

public theorem sum_eqv {ft: Fintype ι} {ft': Fintype ι'} (f: ι -> α) (eqv: ι' ≃ ι) : ∑i: ι, f i = ∑i: ι', f (eqv i) := by
  unfold sum; rw [Fintype.fold_eqv (eqv := eqv)]
  congr; ext i a; dsimp; rw [Equiv.symm_apply]

public theorem sum_empty {ft: Fintype ι} [IsEmpty ι] (f: ι -> α) : ∑i: ι, f i = 0 := by
  unfold sum; rw [Fintype.fold_eqv (eqv := Equiv.empty _ (Fin 0)), Fintype.fold_zero]

public theorem sum_succ (f: Fin (n + 1) -> α) : ∑i: Fin (n + 1), f i = f 0 + ∑i: Fin n, f i.succ := by
  unfold sum; rw [Fintype.fold_succ]

public theorem sum_succ_last (f: Fin (n + 1) -> α) : ∑i: Fin (n + 1), f i = f (.last _) + ∑i: Fin n, f i.castSucc := by
  unfold sum; rw [Fintype.fold_succ_last]

public theorem sum_eq_prod_mul_of_add {ft: Fintype ι} (f: ι -> α) : ∑i, f i = ∏i, MulOfAdd.mk (f i) := by rfl

end Sum

section Prod

variable {ι ι': Type*} [One α] [Mul α] [IsSemigroup α] [IsComm α]

public theorem prod_bij {ft: Fintype ι} {ft': Fintype ι'} (f: ι -> α) (bij: Bijection ι' ι) : ∏i: ι, f i = ∏i: ι', f (bij i) :=
  sum_bij (α := AddOfMul α) f bij

public theorem prod_eqv {ft: Fintype ι} {ft': Fintype ι'} (f: ι -> α) (eqv: ι' ≃ ι) : ∏i: ι, f i = ∏i: ι', f (eqv i) :=
  sum_eqv (α := AddOfMul α) f eqv

public theorem prod_empty {ft: Fintype ι} [IsEmpty ι] (f: ι -> α) : ∏i: ι, f i = 1 :=
  sum_empty (α := AddOfMul α) f

public theorem prod_succ (f: Fin (n + 1) -> α) : ∏i: Fin (n + 1), f i = f 0 * ∏i: Fin n, f i.succ :=
  sum_succ (α := AddOfMul α) f

public theorem prod_succ_last (f: Fin (n + 1) -> α) : ∏i: Fin (n + 1), f i = f (.last _) * ∏i: Fin n, f i.castSucc :=
  sum_succ_last (α := AddOfMul α) f

public theorem prod_eq_sum_add_of_mul {ft: Fintype ι} (f: ι -> α) : ∏i, f i = ∑i, AddOfMul.mk (f i) := by rfl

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
