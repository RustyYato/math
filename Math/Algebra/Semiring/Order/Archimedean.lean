module

public import Math.Algebra.Semiring.Order.Defs
public import Math.Algebra.Monoid.Order.Archimedean

import Math.Algebra.Semiring.Order.Lemmas
import Math.Algebra.Semiring.Defs.Lemmas

namespace Math

variable [SemiringOps α] [IsSemiring α] [LE α] [LT α] [IsOrderedSemiring α]
  [IsArchimedean α] [IsZeroLEOne α] [IsZeroNeOne α]

public theorem exists_natCast_ge (a: α) : ∃n: ℕ, a ≤ n := by
  have ⟨n, hn⟩ := exists_nsmul_ge a 1 (zero_lt_one _)
  exists n; rwa [nsmul_one_eq_natCast] at hn

public theorem exists_natCast_gt [IsOrderedCancelAddCommMonoid α] (a: α) : ∃n: ℕ, a < n := by
  have ⟨n, hn⟩ := exists_natCast_ge a
  exists n + 1;
  apply lt_of_le_of_lt hn
  apply (natCast_lt_natCast _ _).mpr
  apply Nat.lt_succ_self
