module

public import Math.Data.Finite.Algebra.Defs
public import Math.Algebra.Monoid.Defs.Hom

import Math.Data.Equiv.Basic
import Math.Algebra.Monoid.Defs.Lemmas

namespace Math

theorem map_sum'
  {F α β: Type*} {n: ℕ}
  [Zero α] [Add α] [IsAddSemigroup α] [IsAddComm α]
  [Zero β] [Add β] [IsAddSemigroup β] [IsAddComm β]
  [Funlike F α β] [IsZeroHom F α β] [IsAddHom F α β]
  (f: F) (s: Fin n -> α) : f (∑i, s i) = ∑i, f (s i) := by
  induction n with
  | zero => rw [sum_empty, sum_empty, map_zero]
  | succ n ih => rw [sum_succ, sum_succ, map_add, ih]

public theorem map_sum
  {F ι α β: Type*}
  [Fintype ι]
  [Zero α] [Add α] [IsAddSemigroup α] [IsAddComm α]
  [Zero β] [Add β] [IsAddSemigroup β] [IsAddComm β]
  [Funlike F α β] [IsZeroHom F α β] [IsAddHom F α β]
  (f: F) (s: ι -> α) : f (∑i, s i) = ∑i, f (s i) := by
  induction Fintype.toBijection ι using Quotient.ind with | _ bij =>
  rw [sum_bij (bij := bij), sum_bij (bij := bij), map_sum']

public theorem map_prod
  {F ι α β: Type*}
  [Fintype ι]
  [One α] [Mul α] [IsSemigroup α] [IsComm α]
  [One β] [Mul β] [IsSemigroup β] [IsComm β]
  [Funlike F α β] [IsOneHom F α β] [IsMulHom F α β]
  (f: F) (s: ι -> α) : f (∏i, s i) = ∏i, f (s i) := by
  rw [prod_eq_sum_add_of_mul, prod_eq_sum_add_of_mul]
  apply map_sum (F := AddOfMul F) (ι := ι) (α := AddOfMul α) (β := AddOfMul β)
    (AddOfMul.mk f) (fun i => AddOfMul.mk (s i))
