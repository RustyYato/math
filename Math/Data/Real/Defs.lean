module

public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Algebra.Defs.Basic
public import Math.Data.CauSeq.Completion
public import Math.Data.Rat.Order

import Math.Algebra.Ring.Defs.OfEquiv
import Math.Algebra.GroupWithZero.Defs.OfEquiv
import Math.Algebra.Semiring.Char
import Math.Algebra.Norm.Lemmas
import Math.Algebra.Field.Defs.Hom

namespace Math

public structure Real where
  ofCauchy :: toCauchy : CauchySeq.Completion ℚ ℚ

notation "ℝ" => Real

namespace Real

@[expose] public def eqv : CauchySeq.Completion ℚ ℚ ≃ ℝ where
  toFun := ofCauchy
  invFun := toCauchy
  leftInv _ := rfl
  rightInv _ := rfl

public instance [SMul R ℚ] [IsScalarTower R ℚ ℚ] : SMul R ℝ :=
  OfEquiv.instSMul (f := eqv)

public instance : RingOps ℝ where
  toNSMul := inferInstance
  toZSMul := inferInstance
  zero := ⟨0⟩
  one := ⟨1⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add a b := ⟨a.toCauchy + b.toCauchy⟩
  mul a b := ⟨a.toCauchy * b.toCauchy⟩
  neg a := ⟨-a.toCauchy⟩
  sub a b := ⟨a.toCauchy - b.toCauchy⟩
  toPowN := ⟨fun a n => ⟨a.toCauchy ^ n⟩⟩

public instance : LE ℝ where
  le a b := a.toCauchy ≤ b.toCauchy
public instance : LT ℝ where
  lt a b := a.toCauchy < b.toCauchy

public instance : IsPartialOrder ℝ where
  lt_iff_le_and_not_ge {_ _} := lt_iff_le_and_not_ge (α := CauchySeq.Completion ℚ ℚ)
  refl _ := le_refl (α := CauchySeq.Completion ℚ ℚ) _
  htrans := le_trans (α := CauchySeq.Completion ℚ ℚ)
  antisymm {_ _} h g := eqv.symm.inj (le_antisymm (α := CauchySeq.Completion ℚ ℚ) h g)
public instance [LEM] : IsLinearOrder ℝ where
  connected a b := by
    rcases lt_connected a.toCauchy b.toCauchy with h | h | h
    left; assumption
    right; left; cases a; congr
    right; right; assumption

public theorem toCauchy_ne_zero (r: ℝ) (h: r ≠ 0) : r.toCauchy ≠ 0 := by
  cases r; intro g; apply h; congr

macro_rules
| `(tactic|invert_tactic_trivial) => `(tactic|apply toCauchy_ne_zero <;> invert_tactic)

public instance [LEM] : FieldOps ℝ where
  checked_inv a ha := ⟨a.toCauchy⁻¹?⟩
  checked_div a b hb := ⟨a.toCauchy /? b.toCauchy⟩
  checked_pow a n h := ⟨a.toCauchy ^? n⟩

public instance : IsRing ℝ := OfEquiv.instIsRing eqv
public instance : IsComm ℝ := OfEquiv.instIsComm eqv
public instance : IsZeroNeOne ℝ := OfEquiv.instIsZeroNeOne eqv
public instance [LEM] : IsGroupWithZero ℝ := OfEquiv.instIsGroupWithZero eqv
public instance [LEM] : IsField ℝ where

@[expose] public def ratCast : ℚ ↪+* ℝ where
  toFun a := ⟨.const a⟩
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  injective _ _ h := CauchySeq.Completion.const_inj (Real.ofCauchy.inj h)

public instance : HasChar ℝ 0 :=
  HasChar.of_ring_emb ratCast

public instance : IsZeroLEOne ℝ where
  zero_le_one := zero_le_one (α := CauchySeq.Completion ℚ ℚ)
public instance : IsStrictOrderedSemiring ℝ where
  add_le_add_left h _ := add_le_add_left (α := CauchySeq.Completion ℚ ℚ) h _
  mul_pos := mul_pos (α := CauchySeq.Completion ℚ ℚ)
  mul_le_mul_of_nonneg_left h _ := mul_le_mul_of_nonneg_left (α := CauchySeq.Completion ℚ ℚ) h _
  mul_le_mul_of_nonneg_right h _ := mul_le_mul_of_nonneg_right (α := CauchySeq.Completion ℚ ℚ) h _
public instance : IsOrderedCancelAddCommMonoid ℝ where
  le_of_add_le_add_left := le_of_add_le_add_left (α := CauchySeq.Completion ℚ ℚ)

public instance : AlgebraMap ℚ ℝ := ⟨ratCast.toRingHom⟩
public instance : IsAlgebra ℚ ℝ where
  commutes _ _ := mul_comm _ _
  smul_def _ _ := rfl
public instance : IsModule ℚ ℝ := inferInstance

public instance : Coe ℚ ℝ where
  coe := ratCast
public instance : Norm ℝ ℝ where
  norm r := ⟨‖r.toCauchy‖⟩

variable [LEM]

public instance : IsLawfulNorm ℝ ℝ where
  nonneg_norm _ := nonneg_norm (α := CauchySeq.Completion ℚ ℚ) _
  smul_norm a b := by
    have := smul_norm (α := CauchySeq.Completion ℚ ℚ) (κ := CauchySeq.Completion ℚ ℚ) a.toCauchy b.toCauchy
    simp at *; rw [smul_eq_mul]
    apply eqv.symm.inj
    assumption
  norm_add_le_add_norm _ _ := norm_add_le_add_norm (α := CauchySeq.Completion ℚ ℚ) _ _
  norm_eq_zero_iff {a} := by
    apply eqv.symm.inj.eq_iff.symm.trans
    apply Iff.trans (norm_eq_zero_iff (α := CauchySeq.Completion ℚ ℚ))
    exact eqv.symm.inj.eq_iff

public instance : IsLawfulRealAbsoluteValue ℝ where
  norm_of_nonneg _ h := by
    have := norm_of_nonneg (α := CauchySeq.Completion ℚ ℚ) _ h
    exact eqv.symm.inj this

public instance : IsLawfulSubMulNorm ℝ ℝ := inferInstance
public instance : IsLawfulSubInvNorm ℝ ℝ where
  norm_inv_le_const := by
    exists 1; apply And.intro (zero_lt_one _)
    intro a b h
    rw [←norm_mul, h, norm_one]

public theorem exists_rat_gt (r: ℝ) : ∃q: ℚ, r < q := by
  have ⟨q, hq⟩ := r.toCauchy.norm_bounded
  exists q
  apply lt_of_le_of_lt _ hq
  show r ≤ ‖r‖
  exact le_abs r

end Real
