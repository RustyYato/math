module

public import Math.Data.Finite.Algebra.Defs
public import Math.Algebra.MonoidWithZero.Order.Defs

import Math.Algebra.Monoid.Order.Lemmas
import Math.Algebra.MonoidWithZero.Order.Defs

namespace Math

theorem fin_sum_le_sum
  [AddMonoidOps α] [LE α] [LT α]
  [IsOrderedAddCommMonoid α]
  (f g: Fin n -> α) (h: ∀i, f i ≤ g i) : ∑i, f i ≤ ∑i, g i := by
  induction n with
  | zero => rw [sum_zero, sum_zero]
  | succ n ih =>
    rw [sum_succ, sum_succ]
    apply add_le_add; apply h
    apply ih
    intro; apply h

public theorem sum_le_sum
  {ft: Fintype ι}
  [AddMonoidOps α] [LE α] [LT α]
  [IsOrderedAddCommMonoid α]
  (f g: ι -> α) (h: ∀i, f i ≤ g i) : ∑i, f i ≤ ∑i, g i := by
  induction ft.toBijection using Squash.ind with | _ bij =>
  rw [sum_bij _ bij, sum_bij _ bij]; apply fin_sum_le_sum
  intro ; apply h

theorem fin_prod_le_one₀
  [Zero α] [MonoidOps α] [LE α] [LT α] [IsPreorder α]
  [IsMonoid α] [IsComm α] [IsOrderedZeroMul α] [IsZeroLEOne α]
  (f: Fin n -> α) (lb: ∀i, 0 ≤ f i) (ub: ∀i, f i ≤ 1) : ∏i, f i ≤ 1 := by
  induction n with
  | zero => rw [prod_zero]
  | succ n ih =>
    rw [prod_succ]
    apply mul_le_one₀
    left; apply lb; apply ub
    apply ih
    intro; apply lb
    intro; apply ub

public theorem prod_le_one₀
  {ft: Fintype ι}
  [Zero α] [MonoidOps α] [LE α] [LT α] [IsPreorder α]
  [IsMonoid α] [IsComm α] [IsOrderedZeroMul α] [IsZeroLEOne α]
  (f: ι -> α) (lb: ∀i, 0 ≤ f i) (ub: ∀i, f i ≤ 1) : ∏i, f i ≤ 1 := by
  induction ft.toBijection using Squash.ind with | _ bij =>
  rw [prod_bij _ bij]; apply fin_prod_le_one₀
  intro; apply lb
  intro; apply ub
