module

public import Math.Data.CauSeq.Defs
public import Math.Algebra.Ring.Congruence
public import Math.Algebra.Ring.Defs.OfEquiv

namespace Math.CauchySeq

section

variable
  {V 𝕂: Type*}
  [AddGroupOps V] [IsAddGroup V] [IsAddComm V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V] [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V]

public protected structure Con (V 𝕂: Type*) where

public protected def con (V 𝕂: Type*) : CauchySeq.Con V 𝕂 := {}

public instance : RelLike (CauchySeq.Con V 𝕂) (CauchySeq V 𝕂) where
  coeFun _ a b := a ≈ b

public instance : IsCon (CauchySeq.Con V 𝕂) (CauchySeq V 𝕂) where
  toEquiv _ := instSetoid.iseqv
public instance : IsAddCon (CauchySeq.Con V 𝕂) (CauchySeq V 𝕂) where
  resp_add r a b c d h g := by
    apply congr_add
    assumption
    assumption

public protected structure Completion (V 𝕂: Type*)
  [AddGroupOps V] [IsAddGroup V] [IsAddComm V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V] [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V] where
  ofQuot :: toQuot : AlgQuot (CauchySeq.con V 𝕂)

namespace Completion

@[expose] public def mk (s: CauchySeq V 𝕂) : CauchySeq.Completion V 𝕂 where
  toQuot := .mk _ s

public theorem sound {a b: CauchySeq V 𝕂} : a ≈ b -> mk a = mk b := by
  intro h; unfold mk; congr 1; apply AlgQuot.sound; assumption

public theorem exact {a b: CauchySeq V 𝕂} : mk a = mk b -> a ≈ b := by
  intro h; congr 1
  refine AlgQuot.exact (c := CauchySeq.con V 𝕂) ?_
  exact ofQuot.inj h

@[induction_eliminator]
public theorem ind {motive: CauchySeq.Completion V 𝕂 -> Prop} (mk: ∀s, motive (mk s)) (s: CauchySeq.Completion V 𝕂) : motive s := by
  obtain ⟨s⟩ := s
  induction s using AlgQuot.ind
  apply mk

@[expose] public def lift (f: CauchySeq V 𝕂 -> α) (hf: ∀a b, a ≈ b -> f a = f b) (a: CauchySeq.Completion V 𝕂) : α :=
  a.toQuot.lift f hf

@[simp] public theorem lift_mk (f: CauchySeq V 𝕂 -> α) (hf: ∀a b, a ≈ b -> f a = f b) (a: CauchySeq V 𝕂) : lift f hf (mk a) = f a := rfl

section

variable
  {W: Type*}
  [AddGroupOps W] [IsAddGroup W] [IsAddComm W]
  [Norm W 𝕂] [SMul 𝕂 W] [IsLawfulNorm W 𝕂]
  [IsModule 𝕂 W]

@[expose] public def lift₂ (f: CauchySeq V 𝕂 -> CauchySeq W 𝕂 -> α) (hf: ∀a b c d, a ≈ c -> b ≈ d -> f a b = f c d) (a: CauchySeq.Completion V 𝕂) (b: CauchySeq.Completion W 𝕂) : α :=
  a.lift (fun a => b.lift (fun b => f a b) (by
    intro x y h; apply hf; rfl; assumption)) (by
    intro x y h; induction b with
    | mk b => apply hf; assumption; rfl)
@[simp] public theorem lift₂_mk (f: CauchySeq V 𝕂 -> CauchySeq W 𝕂 -> α) (hf: ∀a b c d, a ≈ c -> b ≈ d -> f a b = f c d) (a: CauchySeq V 𝕂) (b: CauchySeq W 𝕂) : lift₂ f hf (mk a) (mk b) = f a b := rfl

end

@[expose] public def const : V -> CauchySeq.Completion V 𝕂 := .mk ∘ .const

@[expose] public def eqv : AlgQuot (CauchySeq.con V 𝕂) ≃ CauchySeq.Completion V 𝕂 where
  toFun := ofQuot
  invFun := toQuot
  leftInv _ := rfl
  rightInv _ := rfl

public instance : Zero (CauchySeq.Completion V 𝕂) where
  zero := const 0

public instance : Add (CauchySeq.Completion V 𝕂) where
  add a b := ⟨a.toQuot + b.toQuot⟩

public instance : Sub (CauchySeq.Completion V 𝕂) where
  sub a b := ⟨a.toQuot - b.toQuot⟩

public instance : Neg (CauchySeq.Completion V 𝕂) where
  neg a := ⟨-a.toQuot⟩

public instance [SMul R V] [SMul R 𝕂] [IsScalarTower R 𝕂 V] : IsSMulCon (CauchySeq.Con V 𝕂) R (CauchySeq V 𝕂) where
  resp_smul _ r a b h := by
    rw [←one_smul (R := 𝕂) a, ←one_smul (R := 𝕂) b,
      ←smul_assoc, ←smul_assoc]
    apply congr_smul
    assumption

public instance instSMul [SMul R V] [SMul R 𝕂] [IsScalarTower R 𝕂 V] : SMul R (CauchySeq.Completion V 𝕂) where
  smul r a := ⟨r • a.toQuot⟩

public instance : SMul ℕ (CauchySeq.Completion V 𝕂) := inferInstance
public instance : SMul ℤ (CauchySeq.Completion V 𝕂) := inferInstance

public instance [SMul R V] [SMul R 𝕂] [IsScalarTower R 𝕂 V] : IsScalarTower R 𝕂 (CauchySeq.Completion V 𝕂) where
  smul_assoc r s a := by induction a; show mk _ = mk _; rw [smul_assoc]

public instance : IsAddGroup (CauchySeq.Completion V 𝕂) :=
  OfEquiv.instIsAddGroup CauchySeq.Completion.eqv

variable [IsLawfulRealAbsoluteValue 𝕂]

public instance : Norm (CauchySeq.Completion V 𝕂) (CauchySeq.Completion 𝕂 𝕂) where
  norm := lift (fun x => mk ‖x‖) <| by
    intro a b h; apply sound; apply congr_norm
    assumption

end Completion

end

namespace Completion

section

variable
  {V 𝕂: Type*}
  [RingOps V] [IsRing V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V]
  [IsLawfulSubMulNorm V 𝕂] [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V]

public instance : IsMulCon (CauchySeq.Con V 𝕂) (CauchySeq V 𝕂) where
  resp_mul _ := congr_mul

public instance : One (CauchySeq.Completion V 𝕂) where
  one := const 1
public instance : NatCast (CauchySeq.Completion V 𝕂) where
  natCast x := const x
public instance : IntCast (CauchySeq.Completion V 𝕂) where
  intCast x := const x

public instance : Mul (CauchySeq.Completion V 𝕂) where
  mul a b := ⟨a.toQuot * b.toQuot⟩

public instance : Pow (CauchySeq.Completion V 𝕂) ℕ where
  pow a n := ⟨a.toQuot ^ n⟩

public instance : IsRing (CauchySeq.Completion V 𝕂) :=
  OfEquiv.instIsRing CauchySeq.Completion.eqv

public instance : SMul (CauchySeq.Completion 𝕂 𝕂) (CauchySeq.Completion V 𝕂) where
  smul := lift₂ (fun r s => mk (r • s)) <| by
    intros; apply sound; apply congr_smul'
    assumption
    assumption

end

section

variable
  {𝕂: Type*}
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulRealAbsoluteValue 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂]

public instance : LT (CauchySeq.Completion 𝕂 𝕂) where
  lt := lift₂ (fun a b => a < b) <| by
    intro a b c d h g; simp; apply Iff.intro
    apply congr_lt; assumption; assumption
    apply congr_lt; symm; assumption; symm; assumption
public instance : LE (CauchySeq.Completion 𝕂 𝕂) where
  le := lift₂ (fun a b => a ≤ b) <| by
    intro a b c d h g; simp; apply Iff.intro
    apply congr_le; assumption; assumption
    apply congr_le; symm; assumption; symm; assumption

public instance : IsPartialOrder (CauchySeq.Completion 𝕂 𝕂) where
  lt_iff_le_and_not_ge {a b} := by
    induction a; induction b
    exact CauchySeq.lt_iff_le_and_not_ge
  refl a := by
    induction a;
    apply CauchySeq.le_refl
    rfl
  htrans {a b c} := by
    induction a; induction b; induction c
    apply CauchySeq.le_trans
  antisymm {a b} := by
    induction a; induction b
    intro h g
    apply sound
    apply CauchySeq.antisymm
    assumption
    assumption
public instance [LEM] : IsLinearOrder (CauchySeq.Completion 𝕂 𝕂) where
  connected a b := by
    induction a with | _ a =>
    induction b with | _ b =>
    rcases CauchySeq.lt_connected a b with _ | _ | _
    left; assumption
    right; left; apply sound; assumption
    right; right; assumption

end

section

variable
  {V 𝕂: Type*} [LEM]
  [RingOps V] [IsRing V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulRealAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V]
  [IsLawfulSubMulNorm V 𝕂] [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V]

public instance : IsLawfulNorm (CauchySeq.Completion V 𝕂) (CauchySeq.Completion 𝕂 𝕂) where
  nonneg_norm a := by induction a; apply nonneg_norm (α := CauchySeq V 𝕂) (κ := CauchySeq 𝕂 𝕂)
  smul_norm k a := by
    induction k; induction a
    show mk _ = mk _; rw [smul_norm]
  norm_add_le_add_norm a b := by
    induction a; induction b
    apply norm_add_le_add_norm (α := CauchySeq V 𝕂) (κ := CauchySeq 𝕂 𝕂)
  norm_eq_zero_iff {a} := by
    induction a
    apply Iff.intro
    intro h; replace h := exact h
    apply sound; apply CauchySeq.norm_eq_zero_iff.mp
    assumption
    intro h; replace h := exact h
    apply sound; apply CauchySeq.norm_eq_zero_iff.mpr
    assumption

public instance : IsLawfulSubMulNorm (CauchySeq.Completion V 𝕂) (CauchySeq.Completion 𝕂 𝕂) where
  norm_mul_le_mul_norm a b := by
    induction a; induction b
    apply norm_mul_le_mul_norm (α := CauchySeq V 𝕂) (κ := CauchySeq 𝕂 𝕂)

public instance [IsLawfulMulNorm V 𝕂] : IsLawfulMulNorm (CauchySeq.Completion V 𝕂) (CauchySeq.Completion 𝕂 𝕂) where
  norm_mul a b := by
    induction a with | _ a =>
    induction b with | _ b =>
    show mk ‖a * b‖ = mk (‖a‖ * ‖b‖)
    congr; ext; apply norm_mul

end

section

variable
  {𝕂: Type*} [LEM]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulRealAbsoluteValue 𝕂]

public instance : IsLawfulRealAbsoluteValue (CauchySeq.Completion 𝕂 𝕂) where
  toIsLawfulNorm := cast (by
    congr; unfold instSMul_1 instSMulOfMul
    congr; ext a b
    induction a
    induction b
    rfl) (instIsLawfulNorm (V := 𝕂) (𝕂 := 𝕂))
  norm_of_nonneg a ha := by
    induction a with | _ a =>
    apply sound; apply CauchySeq.norm_eq_of_nonneg
    assumption

end

end Completion
