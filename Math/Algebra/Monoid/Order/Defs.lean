module

public import Math.Algebra.Monoid.Defs.Basic
public import Math.Data.AddMul.Order
public import Math.Order.Monotone


namespace Math

public class IsZeroLEOne (α: Type*) [LE α] [LT α] [Zero α] [One α] extends IsPartialOrder α where
  zero_le_one : 0 ≤ (1: α)

public class IsOrderedCommMonoid (α: Type*) [LE α] [LT α] [MonoidOps α] extends IsPartialOrder α, IsMonoid α, IsComm α where
  mul_le_mul_left: ∀{a b : α}, a ≤ b → ∀ k, k * a ≤ k * b

public class IsOrderedAddCommMonoid (α: Type*) [LE α] [LT α] [AddMonoidOps α] extends IsPartialOrder α, IsAddMonoid α, IsAddComm α where
  add_le_add_left: ∀{a b : α}, a ≤ b → ∀ k, k + a ≤ k + b

public class IsOrderedCancelCommMonoid (α: Type*) [LT α] [LE α] [MonoidOps α] extends IsOrderedCommMonoid α, IsLeftCancel α where
  le_of_mul_le_mul_left: ∀{a b k: α}, a * b ≤ a * k → b ≤ k

public class IsOrderedCancelAddCommMonoid (α: Type*) [LT α] [LE α] [AddMonoidOps α] extends IsOrderedAddCommMonoid α, IsLeftAddCancel α where
  le_of_add_le_add_left: ∀{a b k: α}, a + b ≤ a + k → b ≤ k

public theorem zero_le_one (α: Type*) [LE α] [LT α] [Zero α] [One α] [IsZeroLEOne α] : 0 ≤ (1: α) := IsZeroLEOne.zero_le_one

public theorem zero_lt_one (α: Type*) [LE α] [LT α] [Zero α] [One α] [IsZeroLEOne α] [IsZeroNeOne α] : 0 < (1: α) := by
  apply lt_iff_le_and_not_ge.mpr
  apply And.intro
  apply zero_le_one
  intro h
  exact zero_ne_one (le_antisymm (zero_le_one _) h)

export IsOrderedCommMonoid (mul_le_mul_left)
export IsOrderedAddCommMonoid (add_le_add_left)
export IsOrderedCancelCommMonoid (le_of_mul_le_mul_left)
export IsOrderedCancelAddCommMonoid (le_of_add_le_add_left)

public instance [LE α] [LT α] [AddMonoidOps α] [IsOrderedAddCommMonoid α] : IsOrderedCommMonoid (MulOfAdd α) where
  mul_le_mul_left := add_le_add_left (α := α)
public instance [LE α] [LT α] [MonoidOps α] [IsOrderedCommMonoid α] : IsOrderedAddCommMonoid (AddOfMul α) where
  add_le_add_left := mul_le_mul_left (α := α)
public instance [LE α] [LT α] [AddMonoidOps α] [IsOrderedCancelAddCommMonoid α] : IsOrderedCancelCommMonoid (MulOfAdd α) where
  le_of_mul_le_mul_left := le_of_add_le_add_left (α := α)
public instance [LE α] [LT α] [MonoidOps α] [IsOrderedCancelCommMonoid α] : IsOrderedCancelAddCommMonoid (AddOfMul α) where
  le_of_add_le_add_left := le_of_mul_le_mul_left (α := α)

public instance : IsZeroLEOne ℕ where
  zero_le_one := by decide
public instance : IsZeroLEOne ℤ where
  zero_le_one := by decide

public instance : IsOrderedCancelAddCommMonoid ℕ where
  add_le_add_left := Nat.add_le_add_left
  le_of_add_le_add_left := Nat.le_of_add_le_add_left
public instance : IsOrderedCancelAddCommMonoid ℤ where
  add_le_add_left := Int.add_le_add_left
  le_of_add_le_add_left := Int.le_of_add_le_add_left

public instance : IsOrderedCommMonoid ℕ where
  mul_le_mul_left h _ := Nat.mul_le_mul_left _ h
