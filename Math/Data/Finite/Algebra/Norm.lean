module

public import Math.Algebra.Norm.Defs
public import Math.Data.Finite.Algebra.Defs
public import Math.Algebra.Monoid.Order.Defs

import Math.Algebra.Monoid.Order.Lemmas

namespace Math

variable
  [AddMonoidOps α] [IsAddMonoid α] [IsAddComm α]
  [AddMonoidOps κ] [IsAddMonoid κ] [IsAddComm κ]
  [Norm α κ] [Norm κ κ] [SMul κ α] [Mul κ]
  [LE κ] [LT κ] [IsOrderedAddCommMonoid κ]
  [IsLawfulNorm α κ]

theorem fin_norm_sum_le_sum_norm (f: Fin n -> α) : ‖∑i, f i‖ ≤ ∑i, ‖f i‖ := by
  induction n with
  | zero => rw [sum_zero, sum_zero, norm_zero]
  | succ n ih =>
    rw [sum_succ, sum_succ]
    apply le_trans
    apply norm_add_le_add_norm
    apply add_le_add_left
    apply ih

public theorem norm_sum_le_sum_norm {ft: Fintype ι} (f: ι -> α) :
  ‖∑i, f i‖ ≤ ∑i, ‖f i‖ := by
  induction ft.toBijection using Squash.ind with | _ bij =>
  rw [sum_bij _ bij, sum_bij _ bij]; apply fin_norm_sum_le_sum_norm
