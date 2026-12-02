module

public import Math.Algebra.Semiring.Order.Defs
public import Math.Algebra.Monoid.Order.Lemmas

namespace Math

section IsStrictOrderedSemiring

variable [LE α] [LT α] [AddMonoidOps α] [One α] [NatCast α] [IsAddMonoidWithOne α]
  [IsZeroLEOne α]

public theorem nonneg_natCast [IsOrderedAddCommMonoid α] (n: ℕ) : 0 ≤ (n: α) := by
  induction n with
  | zero => rw [natCast_zero]
  | succ n ih =>
    rw [natCast_succ]
    apply nonneg_add
    assumption
    apply zero_le_one

variable [IsOrderedCancelAddCommMonoid α] [IsZeroNeOne α]

public theorem natCast_le_natCast (n m: ℕ) : (n: α) ≤ m ↔ n ≤ m := by
  induction n generalizing m with
  | zero =>
    simp; rw [natCast_zero]
    induction m with
    | zero => rw [natCast_zero]
    | succ n ih =>
      rw [natCast_succ]
      apply nonneg_add
      assumption
      apply zero_le_one
  | succ n ih =>
    cases m with
    | zero =>
      simp
      intro g
      rw [natCast_zero, natCast_succ] at g
      have : 1 ≤ (n: α) + 1 := by apply le_add_left; apply nonneg_natCast
      exact zero_ne_one (le_antisymm (zero_le_one _) (le_trans this g))
    | succ m =>
      simp; rw [←ih]
      rw [natCast_succ, natCast_succ]
      apply add_le_add_right_iff

public theorem natCast_lt_natCast (n m: ℕ) : (n: α) < m ↔ n < m := by
  rw [lt_iff_le_and_not_ge, lt_iff_le_and_not_ge, natCast_le_natCast, natCast_le_natCast]

public theorem pos_natCast (n: ℕ) : (0: α) < (n + 1: ℕ) := by
  rw [←natCast_zero]
  apply (natCast_lt_natCast _ _).mpr
  apply Nat.zero_lt_succ
public theorem natCast_succ_ne_zero (n: ℕ) : (n + 1: ℕ) ≠ (0: α) := by
  intro h
  have := h ▸ pos_natCast (α := α) n
  exact lt_irrefl this

public instance (n: ℕ) : NeZero ((n + 1: ℕ): α) where
  out := natCast_succ_ne_zero n

end IsStrictOrderedSemiring
