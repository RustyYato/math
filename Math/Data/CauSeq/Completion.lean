module

public import Math.Data.CauSeq.Defs
public import Math.Algebra.Ring.Congruence

import Math.Algebra.Ring.Defs.OfEquiv
import Math.Algebra.Field.Defs.Hom
import Math.Algebra.Ring.Defs.Lemmas
import Math.Algebra.Field.Order.Lemmas
import Math.Algebra.Field.Defs.Lemmas
import Math.Algebra.GroupWithZero.Defs.Hom
import Math.Algebra.Norm.Lemmas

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

@[expose] public def hrec
  {motive: CauchySeq.Completion V 𝕂 -> Sort*}
  (f: ∀a, motive (mk a))
  (hf: ∀a b, a ≈ b -> f a ≍ f b)
  (a: CauchySeq.Completion V 𝕂) : motive a :=
  a.toQuot.toQuot.hrecOn
    (motive := fun a => motive ⟨⟨a⟩⟩)
    f hf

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

public instance [IsComm V] : IsComm (CauchySeq.Completion V 𝕂) :=
  OfEquiv.instIsComm CauchySeq.Completion.eqv

public instance : SMul (CauchySeq.Completion 𝕂 𝕂) (CauchySeq.Completion V 𝕂) where
  smul := lift₂ (fun r s => mk (r • s)) <| by
    intros; apply sound; apply congr_smul'
    assumption
    assumption

@[expose] public def constHom : V →+* CauchySeq.Completion V 𝕂 where
  toFun := const
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

end

section

variable
  {𝕂: Type*}
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulRealAbsoluteValue 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂]

@[simp] public theorem smul_eq_mul (a b: CauchySeq.Completion 𝕂 𝕂) : HSMul.hSMul (self := @instHSMul _ _ (instSMul_1)) a b = a * b := by
  induction a; induction b
  rfl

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
  {𝕂: Type*}
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulRealAbsoluteValue 𝕂]

public instance [LEM] : IsLawfulNorm (CauchySeq.Completion 𝕂 𝕂) (CauchySeq.Completion 𝕂 𝕂) := cast (by
    congr; unfold instSMul_1 instSMulOfMul
    congr; ext a b
    induction a
    induction b
    rfl) (instIsLawfulNorm (V := 𝕂) (𝕂 := 𝕂))
public instance [LEM] : IsLawfulRealAbsoluteValue (CauchySeq.Completion 𝕂 𝕂) where
  norm_of_nonneg a ha := by
    induction a with | _ a =>
    apply sound; apply CauchySeq.norm_eq_of_nonneg
    assumption

public instance : IsZeroNeOne (CauchySeq.Completion 𝕂 𝕂) where
  zero_ne_one h := by
    have : ¬‖(1: 𝕂)‖ = 0 := by
      intro h
      exact zero_ne_one (of_norm_eq_zero h).symm
    have ⟨k, hk⟩ := (exact h.symm) (‖(1: 𝕂)‖: 𝕂) (by
      apply lt_of_le_of_ne
      apply nonneg_norm
      symm; assumption)
    replace hk : ‖(1: 𝕂) - 0‖ < _ := hk k k (le_refl _) (le_refl _)
    rw [sub_zero] at hk
    exact lt_irrefl hk

theorem eq_or_lt_of_le {a b: CauchySeq.Completion 𝕂 𝕂} : a ≤ b -> a = b ∨ a < b := by
  induction a; induction b
  intro h; rcases CauchySeq.le_iff_eq_or_lt.mp h with h | h
  left; apply sound; assumption
  right; assumption

theorem mul_le_mul_of_nonneg_left : ∀{a b}, a ≤ b → ∀ (c : CauchySeq.Completion 𝕂 𝕂), 0 ≤ c → c * a ≤ c * b := by
  intro a b h c hc
  induction a with | mk a =>
  induction b with | mk b =>
  induction c with | mk c =>
  change c * a ≤ c * b
  rw [CauchySeq.le_iff_nonnneg_sub, ←mul_sub]
  change 0 ≤ (mk c) * (mk b - mk a)
  rcases eq_or_lt_of_le hc with hc | hc
  rw [←hc, zero_mul]
  rcases eq_or_lt_of_le h with h | h
  rw [h, sub_self, mul_zero]
  apply CauchySeq.le_iff_eq_or_lt.mpr
  right; apply CauchySeq.pos_mul
  assumption
  rwa [←CauchySeq.lt_iff_pos_sub]

public instance : IsZeroLEOne (CauchySeq.Completion 𝕂 𝕂) where
  zero_le_one := by
    show (0: CauchySeq 𝕂 𝕂) ≤ (1: CauchySeq 𝕂 𝕂)
    rw [CauchySeq.le_iff_eq_or_lt]; right
    apply CauchySeq.zero_lt_one
public instance : IsStrictOrderedSemiring (CauchySeq.Completion 𝕂 𝕂) where
  mul_le_mul_of_nonneg_left := mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right := by
    intro a b h c hc
    rw [mul_comm _ c, mul_comm _ c]
    apply mul_le_mul_of_nonneg_left
    assumption
    assumption
  mul_pos := by
    intro a b ha hb
    induction a
    induction b
    apply CauchySeq.pos_mul
    assumption
    assumption
  add_le_add_left {a b} h k := by
    induction a with | mk a =>
    induction b with | mk b =>
    induction k with | mk k =>
    change k + a ≤ k + b
    replace h : a ≤ b := h
    rwa [CauchySeq.le_iff_nonnneg_sub, sub_eq_add_neg, ←neg_add_neg,
      add_comm_add, add_neg_cancel, zero_add, ←sub_eq_add_neg, ←CauchySeq.le_iff_nonnneg_sub]
public instance : IsOrderedCancelAddCommMonoid (CauchySeq.Completion 𝕂 𝕂) where
  le_of_add_le_add_left := by
    intro k a b h
    induction a with | mk a =>
    induction b with | mk b =>
    induction k with | mk k =>
    change a ≤ b
    replace h : k + a ≤ k + b := h
    rwa [CauchySeq.le_iff_nonnneg_sub, sub_eq_add_neg, ←neg_add_neg,
      add_comm_add, add_neg_cancel, zero_add, ←sub_eq_add_neg, ←CauchySeq.le_iff_nonnneg_sub] at h

end

section

variable
  {V 𝕂: Type*}
  [RingOps V] [IsRing V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulRealAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V]
  [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V]

public theorem IsLimit (a: CauchySeq V 𝕂) : ∀ε: 𝕂, 0 < ε -> Eventually fun i => ‖mk a - const (a i)‖ < const ε := by
  intro ε ε_pos
  have ⟨k, hk⟩ := a.IsCauchy _ (pos_half ε_pos)
  dsimp at hk; exists k; intro i hi
  change ‖a - CauchySeq.const (a i)‖ < CauchySeq.const ε
  rw [CauchySeq.lt_iff_pos_sub, CauchySeq.pos_iff]
  exists ε /? (2: ℕ); apply And.intro (pos_half ε_pos)
  exists k; intro j hj
  change _ ≤ ε - ‖a j - a i‖
  rw [le_sub_iff_add_le, add_comm, ←le_sub_iff_add_le]
  rw (occs := [1]) [←half_add_half ε, add_sub_cancel]
  apply le_of_lt; apply hk
  assumption
  assumption

theorem const_lt_const {a b: 𝕂} : a < b -> const a < const b := by
  intro h
  show CauchySeq.const a < CauchySeq.const b
  rw [CauchySeq.lt_iff_pos_sub, CauchySeq.pos_iff]
  exists b - a
  apply And.intro
  rwa [lt_sub_iff_add_lt, zero_add]
  exists 0; intro i h;
  rfl

public theorem const_lt_const_iff {a b: 𝕂} : a < b ↔ const a < const b := by
  apply Iff.intro const_lt_const
  intro a_lt_b
  rcases lt_connected a b with h | h | h
  assumption
  rw [h] at a_lt_b; nomatch lt_irrefl a_lt_b
  nomatch lt_asymm a_lt_b (const_lt_const h)

public theorem const_le_const_iff {a b: 𝕂} : a ≤ b ↔ const a ≤ const b := by
  apply Iff.intro
  intro h
  rcases lt_or_eq_of_le h with h | h
  apply le_of_lt; apply const_lt_const; assumption
  rw [h]
  intro h
  rcases eq_or_lt_of_le h with h | h
  · rcases lt_connected a b with g | g | g
    have := const_lt_const g
    rw [h] at this; nomatch lt_irrefl this
    rw[ g]
    have := const_lt_const g
    rw [h] at this; nomatch lt_irrefl this
  · apply le_of_lt
    apply const_lt_const_iff.mpr
    assumption

public theorem norm_bounded (a: CauchySeq.Completion V 𝕂) : ∃q: 𝕂, ‖a‖ < const q := by
  induction a with | mk a =>
  have ⟨B, hB⟩ := a.bounded
  exists B + 1
  show ‖a‖ < CauchySeq.const (B + 1)
  rw [CauchySeq.lt_iff_pos_sub, CauchySeq.pos_iff]
  exists 1; apply And.intro (zero_lt_one _)
  exists 0; intro i hi
  show 1 ≤ (B + 1) - ‖a i‖
  rw [le_sub_iff_add_le, add_comm]
  apply add_le_add_right
  apply hB

public instance [IsZeroNeOne V] : IsZeroNeOne (CauchySeq.Completion V 𝕂) where
  zero_ne_one h := by
    have : ¬‖(1: 𝕂)‖ = 0 := by
      intro h
      exact zero_ne_one (of_norm_eq_zero h).symm
    have : ‖(1: V)‖ ≠ 0 := by
      intro g
      exact zero_ne_one (of_norm_eq_zero g).symm
    have ⟨k, hk⟩ := (exact h.symm) (‖(1: V)‖: 𝕂) (by
      apply lt_of_le_of_ne
      apply nonneg_norm
      symm; assumption)
    replace hk : ‖(1: V) - 0‖ < _ := hk k k (le_refl _) (le_refl _)
    rw [sub_zero] at hk
    exact lt_irrefl (α := 𝕂) (a := ‖(1: V)‖) hk

public theorem const_inj' : Function.Injective (const (V := 𝕂) (𝕂 := 𝕂)) := by
  intro a b g
  rcases lt_connected a b with h | h | h
  · nomatch lt_irrefl (g ▸ const_lt_const h)
  · assumption
  · nomatch lt_irrefl (g ▸ const_lt_const h)

end

section

variable
  {V 𝕂: Type*}
  [FieldOps V] [IsField V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulRealAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V]
  [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V] [IsLawfulSubInvNorm V 𝕂]

public theorem const_inj [ExcludedMiddleEq V] : Function.Injective (const (V := V) (𝕂 := 𝕂)) :=
  field_hom_inj (constHom (V := V) (𝕂 := 𝕂))

variable [LEM] [DecidableEq V] [IsLawfulSubMulNorm V 𝕂]

public instance : CheckedInv? (CauchySeq.Completion V 𝕂) where
  checked_inv := hrec (motive := fun a => a ≠ 0 -> CauchySeq.Completion V 𝕂) (
    fun a ha => mk (a⁻¹?~(fun h => ha (sound h)))) <| by
    intro a b h; apply Function.hfunext
    rw [sound h]; intro h₀ h₁ heq; apply heq_of_eq
    apply sound
    apply congr_inv
    assumption
    exact fun h => h₀ (sound h)

public instance : CheckedDiv? (CauchySeq.Completion V 𝕂) where
  checked_div a b h := a * b⁻¹?

public instance : CheckedZPow? (CauchySeq.Completion V 𝕂) where
  checked_pow a n h :=
    match n with
    | (n: ℕ) => a ^ n
    | Int.negSucc n => a⁻¹? ^ (n + 1)

public instance : IsGroupWithZero (CauchySeq.Completion V 𝕂) where
  div?_eq_mul_inv? _ _ _ := rfl
  powz?_ofNat _ _ := rfl
  powz?_negSucc _ _ _ := rfl
  inv?_mul_cancel a ha := by
    induction a; apply sound
    apply CauchySeq.inv?_mul_cancel
public instance : IsLawfulInv?Right (CauchySeq.Completion V 𝕂) :=
  inferInstance

public instance : IsLeftCancel₀ (CauchySeq.Completion V 𝕂) where
  of_mul_left₀ := by
    intro k a b ha h
    rwa [←one_mul a, ←one_mul b, ←inv?_mul_cancel k, mul_assoc, mul_assoc, h]
public instance : NoZeroDivisors (CauchySeq.Completion V 𝕂) :=
  inferInstance

public instance : IsField (CauchySeq.Completion V 𝕂) where

end

section

variable
  {𝕂: Type*} [LEM]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulRealAbsoluteValue 𝕂]
  [IsLawfulSubInvNorm 𝕂 𝕂] [DecidableEq 𝕂]

public theorem le_of_pointwise_right
  (a: CauchySeq.Completion 𝕂 𝕂) (b: CauchySeq 𝕂 𝕂) :
  (∀i, a ≤ .const (b i)) -> a ≤ (.mk b) := by
  let ops : SemifieldOps (CauchySeq.Completion 𝕂 𝕂) :=
    instSemifieldOpsOfCheckedInv?OfCheckedDiv?OfCheckedZPow?
  have := instIsField (V := 𝕂)
  let constEmb : 𝕂 ↪+* CauchySeq.Completion 𝕂 𝕂 := {
    constHom with
    injective := const_inj'
  }
  have exists_gt: ∀s: CauchySeq.Completion 𝕂 𝕂, ∃r: 𝕂, s < .const r := by
    intro s
    induction s with | _ s =>
    have ⟨B, B_pos, hB⟩ := s.bounded_with 0
    exists B + 1
    show s < _
    rw [CauchySeq.lt_iff_pos_sub, CauchySeq.pos_iff]
    dsimp; exists 1; apply And.intro (zero_lt_one _)
    exists 0; intro i hi
    show 1 ≤ (B + 1) - s i
    rw [le_sub_iff_add_le, add_comm]
    apply add_le_add_right
    apply le_trans _ (hB i)
    apply le_abs
  let b' := CauchySeq.Completion.mk b
  intro pointwise; rw [←not_lt]
  show ¬b' < a; intro h
  let δ := a - b'
  have δ_pos : 0 < δ := by rwa [lt_sub_iff_add_lt, zero_add]
  have ⟨ε, ε_pos, ε_lt_δ⟩: ∃ε: 𝕂, 0 < ε ∧ .const ε < δ := by
    have ⟨ε, hε⟩ := exists_gt δ⁻¹?
    have := (lt_trans (pos_inv? δ δ_pos) hε)
    have := CauchySeq.Completion.const_lt_const_iff.mpr this
    exists ε⁻¹?
    apply And.intro (pos_inv? _ this)
    show constEmb _ < δ
    rw [←inv?_inv? δ, map_inv?]
    apply inv?_lt_inv?
    apply pos_inv?; assumption
    assumption
  replace ⟨k, hk⟩ := IsLimit b ε ε_pos; dsimp at hk
  replace hk : ∀i, k ≤ i -> ‖b' - constEmb (b i)‖ < constEmb ε := hk
  replace hk := hk _ (le_refl _)
  apply not_lt.mpr (pointwise k)
  rw [←sub_add_cancel a b']
  rw [lt_add_iff_sub_lt]
  apply lt_of_le_of_lt
  apply le_abs
  rw [norm_sub_comm]
  apply lt_trans hk
  assumption

public theorem le_of_pointwise_left
  (a: CauchySeq.Completion 𝕂 𝕂) (b: CauchySeq 𝕂 𝕂) :
  (∀i, .const (b i) ≤ a) -> .mk b ≤ a := by
  intro h
  have := le_of_pointwise_right (-a) (-b) ?_
  apply neg_le_neg_iff.mp; assumption
  intro i; show -a ≤ -const (b i); apply neg_le_neg
  apply h

end

end Completion
