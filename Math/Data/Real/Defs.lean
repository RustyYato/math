module

public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Algebra.Defs.Basic
public import Math.Data.CauSeq.Completion
public import Math.Data.Rat.Order

import Math.Algebra.Ring.Defs.OfEquiv
import Math.Algebra.GroupWithZero.Defs.OfEquiv
import Math.Algebra.GroupWithZero.Defs.Hom
import Math.Algebra.Semiring.Char
import Math.Algebra.Norm.Lemmas
import Math.Algebra.Field.Defs.Hom
import Math.Algebra.Field.Defs.Lemmas
import Math.Algebra.Field.Order.Lemmas
import Math.Algebra.Semifield.Order.Archimedean

namespace Math

public structure Real where
  ofCauchy :: toCauchy : CauchySeq.Completion ℚ ℚ

notation "ℝ" => Real

namespace Real

public unsafe instance : Repr ℝ where
  reprPrec r _ := repr <| r.toCauchy.lift (fun s => s 10) lcProof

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
| `(tactic|invert_tactic_trivial_low_priority) => `(tactic|apply toCauchy_ne_zero <;> invert_tactic)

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
public instance : IsOrderedSemiring ℝ where
  add_le_add_left h _ := add_le_add_left (α := CauchySeq.Completion ℚ ℚ) h _
  mul_le_mul_of_nonneg_left h _ := mul_le_mul_of_nonneg_left (α := CauchySeq.Completion ℚ ℚ) h _
  mul_le_mul_of_nonneg_right h _ := mul_le_mul_of_nonneg_right (α := CauchySeq.Completion ℚ ℚ) h _
public instance [LEM] : IsStrictOrderedSemiring ℝ where
  mul_pos := mul_pos (α := CauchySeq.Completion ℚ ℚ)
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

public theorem ratCast_strictMono : IsStrictMonotone ratCast := by
  intro a b; apply CauchySeq.Completion.const_lt_const_iff.mp

public theorem ratCast_le_iff {a b: ℚ} : (a: ℝ) ≤ b ↔ a ≤ b :=
  ratCast_strictMono.le_iff_le
public theorem ratCast_lt_iff {a b: ℚ} : (a: ℝ) < b ↔ a < b := by
  simp [ratCast_le_iff, lt_iff_le_and_not_ge]

public instance : NeZero ((2: ℕ): ℝ) := inferInstance

public theorem half_pown_strictantitone : IsStrictAntitone (fun i: ℕ => ((2: ℕ)⁻¹?: ℚ) ^ i) := by
  intro n i hi; dsimp
  rw [←one_mul (_ ^ n), ←Nat.sub_add_cancel (le_of_lt hi), pown_add]
  apply mul_lt_mul_of_pos_right
  · generalize hk:i - n = k
    cases k with
    | zero => nomatch not_lt_of_le (Nat.le_of_sub_eq_zero hk) hi
    | succ k =>
    clear n i hi hk
    apply of_inv?_lt_inv?
    rw [one_inv?, ←inv?_pown, inv?_inv?]
    · rw [←natCast_pown, ←natCast_one]
      apply (natCast_lt_natCast _ _).mpr
      exact Nat.one_lt_two_pow' k
    · symm; apply ne_of_lt
      apply pos_inv?
      decide
    · decide
  · apply pos_pown
    apply pos_inv?
    decide

public theorem half_pown_antitone : IsAntitone (fun i: ℕ => ((2: ℕ)⁻¹?: ℚ) ^ i) :=
  half_pown_strictantitone.IsAntitone

public theorem eventually_half_pown_le_half_pown (n: ℕ) : Eventually fun i => ((2: ℕ)⁻¹?: ℚ) ^ i ≤ ((2: ℕ)⁻¹?: ℚ) ^ n := by
  exists n; intro i hi
  apply half_pown_antitone; assumption

public theorem eventually_half_pown_lt_half_pown (n: ℕ) : Eventually fun i => ((2: ℕ)⁻¹?: ℚ) ^ i < ((2: ℕ)⁻¹?: ℚ) ^ n := by
  have ⟨k, hk⟩ := eventually_half_pown_le_half_pown (n + 1)
  exists k; intro i hi
  apply lt_of_le_of_lt (hk i hi)
  rw [←mul_one (_ ^ n), pown_succ, ←zero_add (_ * _), add_lt_iff_lt_sub, ←mul_sub]
  apply pos_mul_of_pos
  · apply pos_pown
    apply pos_inv?
    decide
  · decide

public theorem eventually_half_pown_lt (ε: ℚ) (pos: 0 < ε) : Eventually fun i => ((2: ℕ)⁻¹?: ℚ) ^ i < ε := by
  have ⟨n, hn⟩ := Rational.exists_nat_gt (ε⁻¹?)
  exists n; intro i hi
  apply of_inv?_lt_inv?
  rw [←inv?_pown, inv?_inv?]
  · apply lt_of_lt_of_le hn
    rw [←natCast_pown]
    apply (natCast_le_natCast _ _).mpr
    apply le_trans hi
    clear hi n hn pos ε
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pown_succ, Nat.mul_two]
      apply add_le_add ih
      exact Nat.one_le_two_pow
  · symm; apply ne_of_lt; decide +kernel
  · assumption

public theorem IsRatLimit (a: CauchySeq ℚ ℚ) : ∀ε: ℚ, 0 < ε -> Eventually fun i => ‖ofCauchy (.mk a) - ratCast (a i)‖ < ratCast ε := by
  apply CauchySeq.Completion.IsLimit

public instance : IsLawfulRealAbsoluteValue ℝ where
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
  norm_of_nonneg _ h := by
    have := norm_of_nonneg (α := CauchySeq.Completion ℚ ℚ) _ h
    exact eqv.symm.inj this
  le_abs _ := le_abs (α := CauchySeq.Completion ℚ ℚ) _

public instance : IsLawfulSubMulNorm ℝ ℝ := inferInstance
public instance : IsLawfulNormNeg ℝ ℝ where
  norm_neg _ := eqv.symm.inj (norm_neg (α := CauchySeq.Completion ℚ ℚ) _)
public instance : IsLawfulNormLe ℝ where
  norm_le := norm_le (α := CauchySeq.Completion ℚ ℚ)

public theorem exists_rat_gt (r: ℝ) : ∃q: ℚ, r < q := by
  have ⟨q, hq⟩ := r.toCauchy.norm_bounded
  exists q
  apply lt_of_le_of_lt _ hq
  show r ≤ ‖r‖
  exact le_abs r

public instance [LEM] : IsLawfulSubInvNorm ℝ ℝ where
  norm_inv_le_const := by
    exists 1; apply And.intro (zero_lt_one _)
    intro a b h
    rw [←norm_mul, h, norm_one]

public theorem exists_rat_lt (r: ℝ) : ∃q: ℚ, q < r := by
  have ⟨q, hq⟩ := exists_rat_gt (-r)
  exists -q ; rw [←neg_neg r]
  show (-q: ℝ) < - -r
  apply neg_lt_neg
  assumption

public def max (a b: ℝ) : ℝ := (a + b + ‖a - b‖) * ((2: ℕ)⁻¹?: ℚ)
public def min (a b: ℝ) : ℝ := (a + b - ‖a - b‖) * ((2: ℕ)⁻¹?: ℚ)

public instance : Max ℝ where
  max := max
public instance : Min ℝ where
  min := min

theorem min_def (a b: ℝ) : a ⊓ b = (a + b - ‖a - b‖) * ((2: ℕ)⁻¹?: ℚ) := rfl
theorem max_def (a b: ℝ) : a ⊔ b = (a + b + ‖a - b‖) * ((2: ℕ)⁻¹?: ℚ) := rfl

protected theorem max_comm (a b: ℝ) : a ⊔ b = b ⊔ a := by
  rw [max_def, max_def, add_comm a, norm_sub_comm]
protected theorem min_comm (a b: ℝ) : a ⊓ b = b ⊓ a := by
  rw [min_def, min_def, add_comm a, norm_sub_comm]
protected theorem min_le_left (a b: ℝ) : a ⊓ b ≤ a := by
  rw [min_def]
  have := mul_le_mul_of_nonneg_right (b := a * ((2: ℕ): ℚ)) (a := a + b - ‖a - b‖) (c := ((2: ℕ)⁻¹?: ℚ))
  rw [mul_assoc, ←map_mul, mul_inv?_cancel, map_one, mul_one] at this
  apply this
  · rw [map_natCast, ←nsmul_eq_mul_natCast, succ_nsmul, one_nsmul, add_sub_assoc]
    apply add_le_add_left
    apply le_of_add_le_add_right
    rw [sub_add_assoc, neg_add_cancel, add_zero]
    apply le_of_add_le_add_left
    rw [←add_assoc, neg_add_cancel a, zero_add, add_comm, norm_sub_comm, ←sub_eq_add_neg]
    apply le_abs
  · apply le_of_lt
    rw [←map_zero ratCast]
    apply ratCast_lt_iff.mpr
    apply pos_inv?
    apply pos_natCast_succ

protected theorem left_le_max (a b: ℝ) : a ≤ a ⊔ b := by
  rw [max_def]
  have := mul_le_mul_of_nonneg_right (a := a * ((2: ℕ): ℚ)) (b := a + b + ‖a - b‖) (c := ((2: ℕ)⁻¹?: ℚ))
  rw [mul_assoc, ←map_mul, mul_inv?_cancel, map_one, mul_one] at this
  apply this
  · rw [map_natCast, ←nsmul_eq_mul_natCast, succ_nsmul, one_nsmul, add_assoc]
    apply add_le_add_left
    rw [add_comm]
    apply le_of_add_le_add_right
    rw [add_assoc, add_neg_cancel b, add_zero, ←sub_eq_add_neg]
    apply le_abs
  · apply le_of_lt
    apply ratCast_lt_iff.mpr
    apply pos_inv?
    apply pos_natCast_succ

protected theorem max_eq_of_le {a b: ℝ} (h: a ≤ b) : a ⊔ b = b := by
  rw [max_def, norm_sub_comm, norm_of_nonneg, add_comm, sub_add_assoc, ←add_assoc (-a), neg_add_cancel, zero_add]
  rw (occs := [1]) [←one_nsmul b, ←succ_nsmul, nsmul_eq_mul_natCast,
    ←map_natCast ratCast, mul_assoc, ←map_mul]
  rw [mul_inv?_cancel, map_one, mul_one]
  apply le_of_add_le_add_right
  rwa [sub_add_assoc, neg_add_cancel, add_zero, zero_add]

protected theorem min_eq_of_le {a b: ℝ} (h: a ≤ b) : a ⊓ b = a := by
  rw [min_def, norm_sub_comm, norm_of_nonneg, sub_eq_add_neg, neg_sub, sub_eq_add_neg, add_assoc, add_left_comm b, add_neg_cancel, add_zero]
  rw (occs := [1]) [←one_nsmul a, ←succ_nsmul, nsmul_eq_mul_natCast,
    ←map_natCast ratCast, mul_assoc, ←map_mul, mul_inv?_cancel, map_one, mul_one]
  apply le_of_add_le_add_right
  rwa [sub_add_assoc, neg_add_cancel, add_zero, zero_add]

protected theorem min_eq_neg_max_neg {a b: ℝ} : a ⊓ b = -(-a ⊔ -b) := by
  rw [max_def, min_def, neg_mul_left]; congr
  rw [neg_add_neg, ←neg_add_neg, neg_neg, ←sub_eq_add_neg,
    sub_eq_add_neg (-a), neg_neg, ←norm_neg , neg_sub,
    add_comm (-a), ←sub_eq_add_neg]
protected theorem max_le {a b x: ℝ} : a ≤ x -> b ≤ x -> a ⊔ b ≤ x := by
  intro ha hb
  rw [max_def, ←mul_one x, ←map_one ratCast,
    ←mul_inv?_cancel ((2: ℕ): ℚ),
    map_mul, ←mul_assoc]
  apply mul_le_mul_of_nonneg_right
  · rw [add_comm, add_le_iff_le_sub, map_natCast, ←nsmul_eq_mul_natCast]
    apply norm_le
    · apply le_of_add_le_add_right
      rw [sub_add_cancel, neg_sub, ←add_assoc, sub_add_cancel, two_nsmul]
      apply add_le_add <;> assumption
    · apply le_of_add_le_add_right
      rw [sub_add_cancel _ (a + b), add_comm a , ←add_assoc, sub_add_cancel, two_nsmul]
      apply add_le_add <;> assumption
  · rw [←map_zero ratCast]
    apply ratCast_le_iff.mpr
    decide
  · symm; apply ne_of_lt; decide

public instance : IsLattice ℝ where
    left_le_max _ _ := Real.left_le_max _ _
    right_le_max := by intro a b; rw [max_comm]; apply Real.left_le_max
    max_le {x a b} := Real.max_le
    min_le_left _ _ := Real.min_le_left _ _
    min_le_right := by intro a b; rw [min_comm]; apply Real.min_le_left
    le_min {x a b} ha hb := by
      rw [min_eq_neg_max_neg, ←neg_neg x]
      apply neg_le_neg
      apply max_le <;> (apply neg_le_neg; assumption)

variable [LEM]

public theorem eventually_half_pown_lt' (ε: ℝ) (pos: 0 < ε) : Eventually fun i => ((2: ℕ)⁻¹?: ℚ) ^ i < ε := by
  have ⟨q, hq⟩ := exists_rat_gt (ε⁻¹?)
  have q_pos := ratCast_lt_iff.mp (lt_trans (pos_inv? _ pos) hq)
  have ⟨n, hn⟩ := eventually_half_pown_lt _ (pos_inv? _ q_pos)
  exists n; intro i hi
  show ratCast (((2: ℕ): ℚ)⁻¹? ^ i) < ε
  have := inv?_lt_inv? (pos_inv? _ pos) hq
  rw [inv?_inv?] at this
  apply lt_trans _ this; clear this
  rw [show (ratCast q)⁻¹?~(_) = ratCast (q⁻¹?) by
    apply inv?_eq_of_mul
    show ratCast (q * q⁻¹?) = 1
    rw [mul_inv?_cancel]; rfl]
  apply ratCast_lt_iff.mpr
  apply hn
  assumption

public theorem le_of_pointwise_right (a: ℝ) (b: CauchySeq ℚ ℚ) :
  (∀i, a ≤ (b i)) -> a ≤ ofCauchy (.mk b) := by
  apply CauchySeq.Completion.le_of_pointwise_right

public theorem le_of_pointwise_left (a: ℝ) (b: CauchySeq ℚ ℚ) :
  (∀i, (b i: ℝ) ≤ a) -> ofCauchy (.mk b) ≤ a := by
  apply CauchySeq.Completion.le_of_pointwise_left

public instance : IsArchimedean ℝ := IsArchimedean.of_natCast_ge <| by
  intro a
  have ⟨q, hq⟩ := exists_rat_gt a
  have ⟨b, hb⟩ := exists_natCast_ge q
  exists b
  apply le_trans (le_of_lt hq)
  apply ratCast_le_iff.mpr
  assumption

public instance : OfScientific ℝ where
  ofScientific n b m := Real.ratCast (OfScientific.ofScientific n b m)

end Real
