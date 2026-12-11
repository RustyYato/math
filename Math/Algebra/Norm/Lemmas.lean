module

public import Math.Algebra.Norm.Defs
public import Math.Algebra.Semiring.Order.Defs
public import Math.Algebra.Ring.Defs.Basic
public import Math.Algebra.Monoid.Action.Defs.Basic

import Math.Algebra.Ring.Defs.Lemmas
import Math.Algebra.Ring.Order.Lemmas
import Math.Algebra.Group.Action.Defs.Basic
import Math.Algebra.Module.Defs.Basic

namespace Math

section

variable [Norm α κ] [Norm κ κ] [SMul κ α] [Zero α] [Add α]
  [Zero κ] [Add κ] [Mul κ] [LE κ]
  [IsLawfulNorm α κ]

public theorem norm_pos [LT κ] [IsPartialOrder κ] {a: α} : 0 < ‖a‖ ↔ a ≠ 0 := by
  apply Iff.intro
  intro h rfl
  rw [norm_zero] at h
  exact lt_irrefl h
  intro h; apply lt_of_le_of_ne
  apply nonneg_norm
  intro g; apply h; apply of_norm_eq_zero
  exact g.symm

@[simp] public theorem abs_norm [IsLawfulRealAbsoluteValue κ] (a: α) : ‖‖a‖‖ = ‖a‖ := by
  rw [norm_of_nonneg]
  apply nonneg_norm

public instance [LT κ] [IsPreorder κ] [Mul α] [IsLawfulMulNorm α κ] :
  IsLawfulSubMulNorm α κ where
  norm_mul_le_mul_norm _ _ :=  by rw [norm_mul]

end

section

variable
  [Norm α γ] [Norm γ γ]
  [LE γ] [SMul γ α]
  [Zero α] [One α] [Add α] [Mul α]
  [IsLawfulOne α] [IsZeroNeOne α]
  [Zero γ] [One γ] [Add γ] [Mul γ]
  [IsLawfulOne γ] [IsLeftCancel₀ γ]
  [IsLawfulNorm α γ] [IsLawfulMulNorm α γ]

public instance : IsLawfulNormOne α γ where
  norm_one := by
    have : ‖(1: α)‖ = ‖(1: α)‖ * ‖(1: α)‖ := by
      rw (occs := [1]) [←one_mul 1]
      rw [norm_mul]
    rw (occs := [1]) [←mul_one (‖(1: α)‖)] at this
    rw [Eq.comm] at this
    refine of_mul_left₀ (fun h => ?_) this
    exact zero_ne_one (of_norm_eq_zero h).symm

end

section

variable
  [Norm α γ] [Norm γ γ]
  [LE γ] [LT γ] [SMul γ α]
  [RingOps α] [IsRing α] [IsZeroNeOne α]
  [RingOps γ] [IsRing γ] [IsZeroNeOne γ] [NoZeroDivisors γ]
  [IsLawfulNorm α γ] [IsLawfulMulNorm α γ]
  [IsOrderedAddCommMonoid γ] [IsZeroLEOne γ]

@[simp] public theorem norm_neg_one : ‖(-1: α)‖ = 1 := by
  have : ‖(-1: α)‖ ^ 2 = 1 ^ 2 := by
    rw [pown_two, one_pown, ←norm_mul,
      ←neg_mul_left, ←neg_mul_right, neg_neg,
      mul_one, norm_one]
  replace this := sub_eq_zero.mpr this
  rw [sq_sub_sq] at this
  rcases (of_mul_eq_zero this).symm with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := nonneg_norm (-1: α)
    rw [eq_neg_of_add _ _ h] at this
    have := neg_le_neg this
    rw [neg_neg, neg_zero] at this
    exact zero_ne_one (le_antisymm (zero_le_one γ) this)

end

section

variable [Norm α κ] [AddGroupOps α] [IsAddGroup α]

public instance
  [Norm κ κ] [SMul κ α] [LE κ] [LT κ]
  [AddGroupOps α] [IsAddGroup α]
  [RingOps κ] [IsRing κ]
  [IsLawfulNorm α κ]
  [IsLawfulAbsoluteValue κ]
  [IsZeroNeOne κ] [IsZeroLEOne κ]
  [IsOrderedAddCommMonoid κ]
  [NoZeroDivisors κ]
  [IsLawfulOneSMul κ α]
  [IsLawfulZeroSMul κ α]
  [IsLeftDistribSMul κ α]
: IsLawfulNormNeg α κ where
  norm_neg a := by
    rw (occs := [1]) [←one_smul (R := κ) a]
    rw [←neg_smul, smul_norm, norm_neg_one, one_mul]

attribute [simp] norm_neg

public theorem norm_sub_comm [IsLawfulNormNeg α κ] (a b: α) : ‖a - b‖ = ‖b - a‖ := by
  rw [←norm_neg, neg_sub]

end

section

variable
  [Norm κ κ] [LE κ] [LT κ]
  [RingOps κ] [IsRing κ]
  [IsLawfulRealAbsoluteValue κ]
  [IsZeroNeOne κ] [IsZeroLEOne κ]
  [IsOrderedAddCommMonoid κ]
  [IsLinearOrder κ]
  [NoZeroDivisors κ]

public instance : IsLawfulNormLe κ where
  norm_le {a x: κ} := by
    intro ha hb
    rcases le_total a 0
    rwa [←norm_neg, norm_of_nonneg]
    rw [←neg_neg 0, neg_zero]; apply neg_le_neg; assumption
    rwa [norm_of_nonneg]

public instance : IsLawfulNormNatCast κ κ where
  norm_natCast n := by
    rw [norm_of_nonneg]
    apply nonneg_natCast

end

section

variable
  [MonoidOps α] [IsMonoid α]
  [MonoidOps κ] [IsMonoid κ]
  [Add α] [Zero κ] [Add κ] [LE κ] [LT κ]
  [Norm α κ] [Norm κ κ] [SMul κ α]
  [IsLawfulSubMulNorm α κ]
  [IsPreorder κ] [IsOrderedZeroMul  κ]

public theorem norm_pown_le_pown_norm (a: α) (n: ℕ) (hn: 0 < n) : ‖a ^ n‖ ≤ ‖a‖ ^ n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero => rw [pown_one, pown_one]
    | succ n =>
      rw [pown_succ]
      apply le_trans
      apply norm_mul_le_mul_norm
      apply le_trans
      apply mul_le_mul_of_nonneg_right
      apply ih; apply Nat.zero_lt_succ
      apply nonneg_norm
      rw [pown_succ _ (n + 1)]

end

section

variable
  [Norm α κ] [Norm κ κ] [SMul κ α]
  [Zero α] [One α] [NatCast α] [Add α]
  [Zero κ] [One κ] [NatCast κ] [Add κ] [Mul κ] [LE κ]
  [IsLawfulNatCast α] [IsLawfulNatCast κ] [IsLawfulNormNatCast α κ]
  [IsLawfulZero α] [IsLawfulZero κ]

public instance : IsLawfulNormOne α κ where
  norm_one := by rw [←natCast_one, norm_natCast, natCast_one]

end
