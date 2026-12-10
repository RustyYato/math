module

public import Math.Algebra.MonoidWithZero.Order.Defs
public import Math.Algebra.Semiring.Defs.Basic

namespace Math

public class IsOrderedNonUnitalNonAssocSemiring (α: Type*) [LT α] [LE α] [AddMonoidOps α] [Mul α] extends IsNonUnitalNonAssocSemiring α, IsOrderedAddCommMonoid α, IsOrderedZeroMul α where

public class IsOrderedSemiring (α: Type*) [LT α] [LE α] [SemiringOps α] extends IsSemiring α, IsOrderedNonUnitalNonAssocSemiring α, IsZeroLEOne α where

public class IsStrictOrderedNonUnitalNonAssocSemiring (α: Type*)
  [AddMonoidOps α] [Mul α] [LT α] [LE α] extends IsOrderedNonUnitalNonAssocSemiring α where
  mul_pos: ∀{a b: α}, 0 < a -> 0 < b -> 0 < a * b

public class IsStrictOrderedSemiring (α: Type*) [SemiringOps α] [LT α] [LE α] extends
  IsOrderedSemiring α, IsStrictOrderedNonUnitalNonAssocSemiring α, IsZeroNeOne α where

public instance : IsStrictOrderedSemiring ℕ where
  mul_pos := Nat.mul_pos

public instance : IsStrictOrderedSemiring ℤ where
  mul_pos := Int.mul_pos

export IsStrictOrderedNonUnitalNonAssocSemiring (mul_pos)
