module

public import Math.Data.Nonneg.Defs
public import Math.Algebra.Semiring.Order.Defs

import Math.Algebra.Semiring.Order.Lemmas
import Math.Algebra.Semiring.Defs.Lemmas

namespace Math.Nonneg

section

variable [AddMonoidOps α] [One α] [NatCast α] [LE α] [LT α] [IsOrderedAddCommMonoid α]

public instance [IsLawfulNatCast α] [IsZeroLEOne α] : NatCast (Nonneg α) where
  natCast n := {
    val := n
    nonneg := by apply nonneg_natCast
  }

public instance [IsLawfulNatCast α] [IsZeroLEOne α] : IsLawfulNatCast (Nonneg α) where
  natCast_zero := by ext; apply natCast_zero
  natCast_succ n := by ext; apply natCast_succ

public instance [IsLawfulNatCast α] [IsZeroLEOne α] : IsAddMonoidWithOne (Nonneg α) where

end

public instance
  [AddMonoidOps α] [Mul α] [IsNonUnitalNonAssocSemiring α]
  [LE α] [LT α] [IsOrderedAddCommMonoid α]
  [IsLawfulZeroMul α] [IsOrderedZeroMul α]
  : IsNonUnitalNonAssocSemiring (Nonneg α) where
  mul_add _ _ _ := by ext; apply mul_add
  add_mul _ _ _ := by ext; apply add_mul

public instance
  [AddMonoidOps α] [Mul α] [IsNonUnitalSemiring α]
  [LE α] [LT α] [IsOrderedAddCommMonoid α]
  [IsLawfulZeroMul α] [IsOrderedZeroMul α]
  : IsNonUnitalSemiring (Nonneg α) where

public instance
  [AddMonoidOps α] [Mul α] [One α] [NatCast α] [IsNonAssocSemiring α]
  [LE α] [LT α] [IsOrderedAddCommMonoid α]
  [IsLawfulZeroMul α] [IsOrderedZeroMul α] [IsZeroLEOne α]
  : IsNonAssocSemiring (Nonneg α) where

public instance
  [SemiringOps α] [LE α] [LT α] [IsOrderedSemiring α]
  : IsSemiring (Nonneg α) where

public instance
  [SemiringOps α] [LE α] [LT α] [IsOrderedSemiring α]
  : IsOrderedSemiring (Nonneg α) where

public instance
  [SemiringOps α] [LE α] [LT α] [IsStrictOrderedSemiring α]
  : IsStrictOrderedSemiring (Nonneg α) where
  mul_pos := mul_pos (α := α)
