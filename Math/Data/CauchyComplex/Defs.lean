module

public import Math.Data.Rat.Order
public import Math.Data.RSqrtD.Field
public import Math.Data.CauSeq.Completion

import Math.Algebra.Ring.Defs.OfEquiv
import Math.Algebra.GroupWithZero.Defs.OfEquiv
import Math.Algebra.Field.Order.Lemmas
import Math.Algebra.Field.Defs.Lemmas
import Math.Algebra.Group.Action.Defs.Basic
import Math.Algebra.Norm.Lemmas

namespace Math

namespace CauchyComplex

public instance : Norm (RsqrtD ℚ (-1: ℚ)) ℚ where
  norm a := ‖a.real‖ + ‖a.imag‖
public instance : RsqrtD.NoSolution ℚ (-1: ℚ) where
  sq_ne_r a h := by
    rw [map_neg, map_one] at h
    have := nonneg_sq a; rw [h] at this
    apply not_lt_of_le this;
    rw [←neg_zero]; apply neg_lt_neg
    exact zero_lt_one _

public theorem norm_def (a: RsqrtD ℚ (-1: ℚ)) : ‖a‖ = ‖a.real‖ + ‖a.imag‖ := rfl

public instance : IsLawfulNorm (RsqrtD ℚ (-1: ℚ)) ℚ where
  nonneg_norm a := by apply nonneg_add <;> apply nonneg_norm
  smul_norm k a := by simp [norm_def, smul_norm, mul_add]
  norm_eq_zero_iff {a} := by
    rw [norm_def]
    apply Iff.intro
    · intro h
      have : ‖a.imag‖ = 0 := by
        apply le_antisymm
        apply neg_le_neg_iff.mp
        rw [←eq_neg_of_add _ _ h, neg_zero]; apply nonneg_norm
        apply nonneg_norm
      rw [this, add_zero] at h
      ext <;> apply norm_eq_zero_iff.mp <;> assumption
    · intro rfl; rfl
  norm_add_le_add_norm a b := by
    simp [norm_def]
    rw [add_comm_add]
    apply add_le_add <;> apply norm_add_le_add_norm
public instance : IsLawfulSubInvNorm (RsqrtD ℚ (-1: ℚ)) ℚ where
  norm_mul_le_mul_norm a b := by
    simp [norm_def, neg_smul, one_smul, add_mul, mul_add]
    rw [←neg_mul_left]
    apply le_trans; apply add_le_add <;> apply norm_add_le_add_norm
    rw [norm_neg]; apply le_of_eq
    simp [norm_mul]
    have : Std.Commutative (α := ℚ) (· + ·) := ⟨(add_comm · ·)⟩
    have : Std.Associative (α := ℚ) (· + ·) := ⟨add_assoc⟩
    ac_rfl
  norm_inv_le_const := by
    exists ((2: ℕ): ℚ)
    apply And.intro; decide
    intro a b h
    simp [norm_def, mul_add, add_mul]
    have := eq_inv?_of_mul a b h
    have magsq_def : b.real * b.real + b.imag * b.imag = b.magnitude_sq := by
      unfold RsqrtD.magnitude_sq
      rw [neg_smul, sub_eq_add_neg, neg_neg, one_smul, pown_two, pown_two]
    simp [this, ←norm_mul]
    rw [add_comm ‖_ * _ * b.imag‖, add_comm_add]
    rw [mul_assoc, mul_assoc, norm_mul, norm_mul _ (_ * _), ←mul_add]
    rw [←neg_mul_left, norm_neg]
    rw [norm_of_nonneg, norm_of_nonneg, norm_of_nonneg]
    rw [magsq_def, inv?_mul_cancel]
    rw [←add_comm, natCast_succ]
    apply add_le_add_right
    · simp [←magsq_def, ←pown_two]; obtain ⟨x,y⟩ := b; dsimp
      rw [←neg_mul_right, ←neg_mul_left, norm_neg, mul_assoc, mul_assoc, mul_comm _ (_ * _), mul_comm _ (_ * _),
        mul_comm y, ←two_nsmul]
      have : (x ^ 2 + y ^ 2) ≠ 0 := by
        rw [pown_two, pown_two, magsq_def]
        apply RsqrtD.magnitude_sq_ne_zero'
        intro h; cases h
        replace h : a * 0 = 1 := h
        rw [mul_zero] at h; nomatch h
      have : 0 < (x ^ 2 + y ^ 2) := by
        apply lt_of_le_of_ne
        apply nonneg_add <;> apply nonneg_sq
        symm; assumption
      rw [norm_mul, norm_of_nonneg (_⁻¹?~(_))]
      · apply le_of_mul_le_mul_of_pos_right
        exact this
        rw [smul_mul, mul_assoc, inv?_mul_cancel, mul_one]
        rw [nsmul_eq_natCast_mul, norm_mul, natCast_one, one_mul]
        rw [←zero_add (_ * _), add_le_iff_le_sub]
        rw [sub_eq_add_neg, add_right_comm, ←sub_eq_add_neg]
        rw [←norm_of_nonneg (x ^ 2) (nonneg_sq _), ←norm_of_nonneg (y ^ 2) (nonneg_sq _)]
        have (q: ℚ) : ‖q ^ 2‖ = ‖q‖ ^ 2 := by rw [pown_two, pown_two, norm_mul]
        rw [this, this, ←sub_sq]
        apply nonneg_sq
      · apply le_of_lt; apply pos_inv?; assumption
    · rw [←pown_two]; apply nonneg_sq
    · rw [←pown_two]; apply nonneg_sq
    · apply le_of_lt; apply pos_inv?
      apply lt_of_le_of_ne
      rw [←magsq_def]; apply nonneg_add <;> (rw [←pown_two]; apply nonneg_sq)
      symm; apply RsqrtD.magnitude_sq_ne_zero'
      intro rfl
      rw [mul_zero] at h; nomatch h
public instance : IsLawfulNormOne (RsqrtD ℚ (-1: ℚ)) ℚ where
  norm_one := rfl

end CauchyComplex

public structure CauchyComplex extends toCauchy : CauchySeq.Completion (RsqrtD ℚ (-1: ℚ)) ℚ where
  ofCauchy ::

namespace CauchyComplex

public def eqv : CauchySeq.Completion (RsqrtD ℚ (-1: ℚ)) ℚ ≃ CauchyComplex where
  toFun := ofCauchy
  invFun := toCauchy
  leftInv _ := rfl
  rightInv _ := rfl

public instance : RingOps CauchyComplex where
  zero := ⟨0⟩
  one := ⟨1⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add a b := ⟨a.toCauchy + b.toCauchy⟩
  sub a b := ⟨a.toCauchy - b.toCauchy⟩
  neg a := ⟨-a.toCauchy⟩
  mul a b := ⟨a.toCauchy * b.toCauchy⟩
  toPowN := ⟨fun a n => ⟨a.toCauchy ^ n⟩⟩
  toNSMul := ⟨fun n a => ⟨n • a.toCauchy⟩⟩
  toZSMul := ⟨fun n a => ⟨n • a.toCauchy⟩⟩

public def ringEqv : CauchySeq.Completion (RsqrtD ℚ (-1: ℚ)) ℚ ≃+* CauchyComplex where
  toEquiv := eqv
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

public instance : IsRing CauchyComplex := OfEquiv.instIsRing eqv
public instance : IsComm CauchyComplex := OfEquiv.instIsComm eqv

public theorem toCauchy_ne_zero (x: CauchyComplex) : x ≠ 0 -> x.toCauchy ≠ 0 := by
  intro g h; apply g
  cases x; congr

macro_rules
| `(tactic|invert_tactic_trivial_low_priority) => `(tactic|apply toCauchy_ne_zero <;> invert_tactic)

macro_rules
| `(tactic|invert_tactic_trivial_low_priority) => `(tactic|apply toCauchy_ne_zero <;> invert_tactic)

public instance [LEM] : GroupWithZeroOps CauchyComplex where
  checked_inv a ha := ⟨a.toCauchy⁻¹?⟩
  checked_div a b h := ⟨a.toCauchy /? b.toCauchy⟩
  checked_pow a n h := ⟨a.toCauchy ^? n⟩

public instance [LEM] : FieldOps CauchyComplex := inferInstance

public instance [LEM] : IsGroupWithZero CauchyComplex := OfEquiv.instIsGroupWithZero eqv
public instance [LEM] : IsField CauchyComplex where
