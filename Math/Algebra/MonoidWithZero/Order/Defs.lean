module

public import Math.Algebra.MonoidWithZero.Defs.Basic
public import Math.Algebra.Monoid.Order.Defs

import Math.Algebra.Monoid.Order.Lemmas

namespace Math

public class IsOrderedZeroMul (α: Type*) [LE α] [LT α] [Mul α] [Zero α] extends IsLawfulZeroMul α where
  mul_le_mul_of_nonneg_left: ∀{a b: α}, a ≤ b -> ∀c, 0 ≤ c -> c * a ≤ c * b
  mul_le_mul_of_nonneg_right: ∀{a b: α}, a ≤ b -> ∀c, 0 ≤ c -> a * c ≤ b * c

export IsOrderedZeroMul (
  mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right
)

public theorem nonneg_mul
  [LE α] [LT α] [Mul α] [Zero α] [IsOrderedZeroMul α]
  {a b: α} (ha: 0 ≤ a) (hb: 0 ≤ b) : 0 ≤ a * b := by
  have := mul_le_mul_of_nonneg_left hb _ ha
  rwa [mul_zero] at this

public instance instIsOrderedZeroMul [LE α] [LT α] [MonoidOps α] [Zero α] [IsLawfulZeroMul α] [IsZeroLEOne α] [IsOrderedCommMonoid α] : IsOrderedZeroMul α where
  mul_le_mul_of_nonneg_left {a b} h k hk := by
    apply mul_le_mul_left
    assumption
  mul_le_mul_of_nonneg_right  {a b} h k hk := by
    apply mul_le_mul_right
    assumption

public instance : IsOrderedZeroMul ℕ := inferInstance
public instance : IsOrderedZeroMul ℤ where
  mul_le_mul_of_nonneg_left {_ _} h _:= Int.mul_le_mul_of_nonneg_left h
  mul_le_mul_of_nonneg_right {_ _} h _:= Int.mul_le_mul_of_nonneg_right h
