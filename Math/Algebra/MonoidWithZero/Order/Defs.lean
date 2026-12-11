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

public theorem nonneg_pown
  [Zero α] [One α] [Mul α] [Pow α ℕ] [LE α] [LT α]
  [IsLawfulPowN α] [IsZeroLEOne α] [IsOrderedZeroMul α]
  {a: α} (ha: 0 ≤ a) (n: ℕ) : 0 ≤ a ^ n := by
  induction n with
  | zero => rw [pown_zero]; apply zero_le_one
  | succ n ih =>
    rw [pown_succ]; apply nonneg_mul
    assumption
    assumption

public theorem mul_le_one₀
  [Zero α] [MonoidOps α] [LE α] [LT α]
  [IsMonoid α] [IsZeroLEOne α] [IsOrderedZeroMul α]
  {a b: α} (nn: 0 ≤ a ∨ 0 ≤ b) (ha: a ≤ 1) (hb: b ≤ 1) : a * b ≤ 1 := by
  rw [←mul_one 1]
  cases nn
  apply le_trans
  apply mul_le_mul_of_nonneg_left
  assumption; assumption
  apply mul_le_mul_of_nonneg_right
  assumption; apply zero_le_one
  apply le_trans
  apply mul_le_mul_of_nonneg_right
  assumption; assumption
  apply mul_le_mul_of_nonneg_left
  assumption; apply zero_le_one

public theorem pown_le_pown_of_nonneg
  [Zero α] [One α] [Mul α] [Pow α ℕ] [LE α] [LT α]
  [IsLawfulPowN α] [IsZeroLEOne α] [IsOrderedZeroMul α]
  {a b: α} (ha: 0 ≤ a) (h: a ≤ b) (n: ℕ) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => rw [pown_zero, pown_zero]
  | succ n ih =>
    rw [pown_succ, pown_succ]
    apply le_trans; apply mul_le_mul_of_nonneg_left
    apply h; apply nonneg_pown; assumption
    apply mul_le_mul_of_nonneg_right
    assumption
    apply le_trans ha
    assumption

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
