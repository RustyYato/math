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

public theorem pos_pown
  [SemiringOps α] [LE α] [LT α] [IsStrictOrderedSemiring α]
  {a: α} (n: ℕ) (ha: 0 < a) : 0 < a ^ n := by
  induction n with
  | zero => rw [pown_zero]; apply zero_lt_one
  | succ n ih =>
    rw [pown_succ]
    apply mul_pos
    assumption
    assumption

public theorem pown_strict_mono
  [SemiringOps α] [LE α] [LT α] [IsStrictOrderedSemiring α]
  [IsComm α] [IsLeftCancel₀ α]
  (n: ℕ) (hn: 0 < n := by exact Nat.zero_lt_succ _) : IsStrictMonotone (fun a: Nonneg α => a ^ n) := by
  intro a b h; dsimp
  induction n with
  | zero => contradiction
  | succ n ih =>
    clear hn
    cases n with
    | zero => rwa [pown_one, pown_one]
    | succ n =>
      rw [pown_succ, pown_succ b]
      apply lt_of_le_of_lt
      apply mul_le_mul_right; apply le_of_lt; apply ih
      apply Nat.zero_lt_succ
      apply lt_iff_le_and_not_ge.mpr
      apply And.intro
      apply mul_le_mul_left; apply le_of_lt; assumption
      intro g
      rw [of_mul_left₀ ?_ (le_antisymm g (mul_le_mul_left (le_of_lt h) _))] at h
      exact lt_irrefl h
      clear g ih
      apply ne_of_gt
      apply pos_pown
      exact lt_of_le_of_lt a.nonneg h
