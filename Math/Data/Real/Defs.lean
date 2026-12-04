module

public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Algebra.Defs.Basic
public import Math.Data.CauSeq.Completion
public import Math.Data.Rat.Order

import Math.Algebra.Ring.Defs.OfEquiv
import Math.Algebra.GroupWithZero.Defs.OfEquiv
import Math.Algebra.Semiring.Char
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

end Real
