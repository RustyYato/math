module

public import Math.Data.Nonneg.Semiring
public import Math.Algebra.Semifield.Defs.Basic

import Math.Algebra.Semifield.Order.Lemmas
import Math.Algebra.Semifield.Defs.Lemmas

namespace Math.Nonneg

public theorem nonneg_val_ne_zero [Zero α] [LE α] [LT α] [IsPreorder α] (a: Nonneg α) (ha: a ≠ 0) : a.val ≠ 0 := by
  intro h; apply ha; ext; assumption

public theorem nonneg_ne_zero_of_val [Zero α] [LE α] [LT α] [IsPreorder α] (a: Nonneg α) (ha: a.val ≠ 0) : a ≠ 0 := by
  intro h; apply ha; rw [h]; rfl

macro_rules
| `(tactic|invert_tactic_trivial_low_priority) => `(tactic|apply nonneg_val_ne_zero <;> assumption)

macro_rules
| `(tactic|invert_tactic_trivial_low_priority) => `(tactic|apply nonneg_ne_zero_of_val <;> invert_tactic)

variable [SemifieldOps α] [IsSemifield α]
  [LE α] [LT α] [IsOrderedSemiring α] [IsLinearOrder α]

public instance
  : CheckedInv? (Nonneg α) where
  checked_inv a ha := {
    val := a.val⁻¹?
    nonneg := by
      apply le_of_lt
      apply pos_inv? (α := α)
      apply lt_of_le_of_ne a.nonneg
      symm; invert_tactic
  }
public instance
  : GroupWithZeroOps (Nonneg α) where
  checked_div a b ha := {
    val := a.val /? b.val
    nonneg := by
      rw [div?_eq_mul_inv?]
      exact (a * b⁻¹?).nonneg
  }
  checked_pow a n ha := {
    val := a.val ^? n
    nonneg := by
      cases n with
      | ofNat n =>
        rw [powz?_ofNat]
        exact (a ^ n).nonneg
      | negSucc n =>
        rw [powz?_negSucc]
        exact (a⁻¹? ^ (n + 1)).nonneg
  }

public instance : IsSemifield (Nonneg α) where
  div?_eq_mul_inv? _ _ _ := by ext; apply div?_eq_mul_inv? (α := α)
  inv?_mul_cancel _ _ := by ext; apply inv?_mul_cancel
  powz?_ofNat _ _ := by ext; apply powz?_ofNat
  powz?_negSucc _ _ _ := by ext; apply powz?_negSucc
