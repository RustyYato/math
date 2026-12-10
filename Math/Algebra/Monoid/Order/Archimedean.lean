module

public import Math.Algebra.Monoid.Order.Defs

import Math.Algebra.Monoid.Defs.Lemmas

namespace Math

public class IsArchimedean (α: Type*) [AddMonoidOps α] [LE α] [LT α] [IsOrderedAddCommMonoid α] where
  exists_nsmul_ge (a b: α) (hb: 0 < b) :  ∃n: ℕ, a ≤ n • b

export IsArchimedean (exists_nsmul_ge)

public instance : IsArchimedean ℕ where
  exists_nsmul_ge a b hb := by
    exists a
    show a ≤ a * b
    exact Nat.le_mul_of_pos_right a hb

public instance : IsArchimedean ℤ where
  exists_nsmul_ge a b hb := by
    exists a.natAbs
    match b with
    | (b: ℕ) =>
    show _ ≤ _ * _
    rw [←Int.natCast_mul]
    apply le_trans
    apply Int.le_natAbs
    apply Int.ofNat_le.mpr
    apply Nat.le_mul_of_pos_right
    apply Int.ofNat_lt.mp; assumption
