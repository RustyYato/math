module

public import Math.Data.Real.Defs
public import Math.Data.RSqrtD.Field

import Math.Algebra.Field.Order.Lemmas
import Math.Algebra.Ring.Defs.OfEquiv
import Math.Algebra.GroupWithZero.Defs.OfEquiv

namespace Math

public instance [LEM] : RsqrtD.NoSolution ℝ (-1: ℚ) where
  sq_ne_r a h := by
    rw [map_neg, map_one] at h
    have := nonneg_sq a; rw [h] at this
    apply not_lt_of_le this;
    rw [←neg_zero]; apply neg_lt_neg
    exact zero_lt_one _

@[ext] public structure Complex extends toRSqrtD : RsqrtD ℝ (-1: ℚ) where
  ofRSqrtD ::

notation "ℂ" => Complex

public unsafe instance : Repr Complex where
  reprPrec c _ := repr c.real ++ " + " ++ repr c.imag ++ " i"

namespace Complex

public def eqv : RsqrtD ℝ (-1: ℚ) ≃ ℂ where
  toFun := ofRSqrtD
  invFun := toRSqrtD
  leftInv _ := rfl
  rightInv _ := rfl

public instance : RingOps ℂ where
  zero := ⟨0⟩
  one := ⟨1⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add a b := ⟨a.toRSqrtD + b.toRSqrtD⟩
  sub a b := ⟨a.toRSqrtD - b.toRSqrtD⟩
  neg a := ⟨-a.toRSqrtD⟩
  mul a b := ⟨a.toRSqrtD * b.toRSqrtD⟩
  toPowN := ⟨fun a n => ⟨a.toRSqrtD ^ n⟩⟩
  toNSMul := ⟨fun n a => ⟨n • a.toRSqrtD⟩⟩
  toZSMul := ⟨fun n a => ⟨n • a.toRSqrtD⟩⟩

public def ringEqv : RsqrtD ℝ (-1: ℚ) ≃+* ℂ where
  toEquiv := eqv
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

public instance : IsRing ℂ := OfEquiv.instIsRing eqv
public instance : IsComm ℂ := OfEquiv.instIsComm eqv

public theorem toRSqrtD_ne_zero (x: ℂ) : x ≠ 0 -> x.toRSqrtD ≠ 0 := by
  intro g h; apply g
  cases x; congr

macro_rules
| `(tactic|invert_tactic_trivial) => `(tactic|apply toRSqrtD_ne_zero <;> invert_tactic)

macro_rules
| `(tactic|invert_tactic_trivial) => `(tactic|apply toRSqrtD_ne_zero <;> invert_tactic)

public instance [LEM] : GroupWithZeroOps ℂ where
  checked_inv a ha := ⟨a.toRSqrtD⁻¹?⟩
  checked_div a b h := ⟨a.toRSqrtD /? b.toRSqrtD⟩
  checked_pow a n h := ⟨a.toRSqrtD ^? n⟩

public instance [LEM] : FieldOps ℂ := inferInstance

public instance [LEM] : IsGroupWithZero ℂ := OfEquiv.instIsGroupWithZero eqv
public instance [LEM] : IsField ℂ where

public def ofReal : ℝ ↪+* ℂ := RingEmbedding.trans RsqrtD.ofReal { ringEqv.toRingHom with injective := ringEqv.inj }
public instance : HasChar ℂ 0 := HasChar.of_ring_emb ofReal

public instance : AlgebraMap ℝ ℂ where
  toRingHom := ofReal.toRingHom
public instance : SMul ℝ ℂ where
  smul r c := ofReal r • c

public instance : IsAlgebra ℝ ℂ where
  smul_def _ _ := rfl
  commutes _ _ := mul_comm _ _
