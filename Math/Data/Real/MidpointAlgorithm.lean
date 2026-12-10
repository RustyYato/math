module

public import Math.Data.Real.Defs
public import Math.Order.Set

import Math.Logic.UniqueChoice
import Math.Algebra.Field.Order.Lemmas
import Math.Algebra.Norm.Lemmas
import Math.Algebra.Field.Defs.Lemmas

namespace Math.Real

variable {U: Set ℚ} [∀x, Decidable (x ∈ U)]

structure Cut (U: Set ℚ) [∀x, Decidable (x ∈ U)] where
  lower: ℚ
  upper: ℚ
  closed_upwards: ∀x ∈ U, ∀y, x ≤ y -> y ∈ U
  lower_lt_upper: lower < upper
  lower_mem: lower ∈ Uᶜ
  upper_mem: upper ∈ U

protected def Cut.midpoint (g: Cut U) : ℚ := midpoint g.lower g.upper

def Cut.step_up (g: Cut U) (hm: g.midpoint ∈ Uᶜ) : Cut U where
  lower := g.midpoint
  upper := g.upper
  closed_upwards := g.closed_upwards
  lower_lt_upper := midpoint_lt g.lower_lt_upper
  lower_mem := hm
  upper_mem := g.upper_mem

def Cut.step_down (g: Cut U) (hm: g.midpoint ∈ U) : Cut U where
  lower := g.lower
  upper := g.midpoint
  closed_upwards := g.closed_upwards
  lower_lt_upper := lt_midpoint g.lower_lt_upper
  lower_mem := g.lower_mem
  upper_mem := hm

def Cut.step (g: Cut U) : Cut U :=
  if hm:g.midpoint ∈ U then
    g.step_down hm
  else
    g.step_up <| by assumption

def generate (g: Cut U) : ℕ -> ℚ × ℚ
| 0 => (g.lower, g.upper)
| i + 1 => generate g.step i

def lowerBounds (g: Cut U) (i: ℕ) : ℚ :=
  (generate g i).fst

def upperBounds (g: Cut U) (i: ℕ) : ℚ :=
  (generate g i).snd

@[simp] theorem lowerBounds_zero
  (g: Cut U) :
  lowerBounds g 0 = g.lower := rfl
@[simp] theorem lowerBounds_succ
  (g: Cut U) i :
  lowerBounds g (i + 1) = lowerBounds g.step i := rfl

@[simp] theorem upperBounds_zero
  (g: Cut U) :
  upperBounds g 0 = g.upper := rfl
@[simp] theorem upperBounds_succ
  (g: Cut U) i :
  upperBounds g (i + 1) = upperBounds g.step i := rfl

theorem lower_le_step (g: Cut U) : g.lower ≤ g.step.lower := by
  unfold Cut.step
  split;
  rfl; apply le_of_lt
  apply lt_midpoint g.lower_lt_upper

theorem step_le_upper (g: Cut U) : g.step.upper ≤ g.upper := by
  unfold Cut.step
  split;
  apply le_of_lt
  apply midpoint_lt g.lower_lt_upper
  rfl

theorem lowerBounds_monotone
  (g: Cut U)
  : IsMonotone (lowerBounds g) := by
  intro i j i_le_j
  induction i generalizing g j with
  | zero =>
    clear i_le_j
    show g.lower ≤ _
    induction j generalizing g with
    | zero => rfl
    | succ j ih =>
      simp
      apply le_trans _ (ih _)
      apply lower_le_step
  | succ i ih =>
    match j with
    | j + 1 =>
    simp
    apply ih
    apply Nat.le_of_succ_le_succ
    assumption

theorem upperBounds_antitone
  (g: Cut U)
  : IsAntitone (upperBounds g) := by
  intro i j i_le_j
  induction i generalizing g j with
  | zero =>
    clear i_le_j
    show _ ≤ g.upper
    induction j generalizing g with
    | zero => rfl
    | succ j ih =>
      simp
      apply le_trans (ih _)
      apply step_le_upper
  | succ i ih =>
    match j with
    | j + 1 =>
    simp
    apply ih
    apply Nat.le_of_succ_le_succ
    assumption

theorem lowerBounds_mem (g: Cut U) (i: ℕ) :
  lowerBounds g i ∈ Uᶜ := by
  induction i generalizing g with
  | zero => exact g.lower_mem
  | succ g ih => apply ih
theorem upperBounds_mem (g: Cut U) (i: ℕ) :
  upperBounds g i ∈ U := by
  induction i generalizing g with
  | zero => exact g.upper_mem
  | succ g ih => apply ih
theorem lowerBounds_mem' (g: Cut U) (i: ℕ) :
  lowerBounds g i ∈ U.lowerBounds := by
  intro x hx; apply not_lt.mp; intro h
  have := g.closed_upwards x hx _ (le_of_lt h)
  have := lowerBounds_mem g i
  contradiction
theorem upperBounds_mem' (g: Cut U) (i: ℕ) :
  upperBounds g i ∈ U.lowerBounds.upperBounds := by
  intro x hx
  apply hx
  apply upperBounds_mem

theorem lowerBound_lt_upperBound (g: Cut U) (i j: ℕ) : lowerBounds g i < upperBounds g j := by
  induction i generalizing g j with
  | zero =>
    simp; induction j generalizing g with
    | zero => simp; exact g.lower_lt_upper
    | succ i ih =>
      simp; apply lt_of_le_of_lt
      apply lower_le_step
      apply ih
  | succ i ih =>
    cases j with
    | succ j => simp; apply ih
    | zero =>
      simp; apply flip lt_of_lt_of_le
      apply step_le_upper
      generalize g.step = G; clear g ih
      induction i generalizing G with
      | zero => simp; exact G.lower_lt_upper
      | succ i ih =>
        simp; apply lt_of_lt_of_le
        apply ih
        apply step_le_upper

theorem step_difference (g: Cut U) : g.step.upper - g.step.lower = (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) := by
  unfold Cut.step
  split
  · unfold Cut.step_down Cut.midpoint midpoint; dsimp
    rw [div?_eq_mul_inv?, add_mul, add_comm, add_sub_assoc,
      sub_mul, ←neg_sub, ←sub_eq_add_neg]
    rw (occs := [1]) [←mul_one g.lower, ←mul_sub]
    rfl
  · unfold Cut.step_up Cut.midpoint midpoint; dsimp
    rw [div?_eq_mul_inv?, add_mul, add_comm,
      sub_eq_add_neg, ←neg_add_neg,
      ←add_assoc, ←sub_eq_add_neg,
      ←sub_eq_add_neg,
      sub_mul]
    rw (occs := [1]) [←mul_one g.upper, ←mul_sub]
    rfl

theorem difference (g: Cut U) (i: ℕ) : upperBounds g i - lowerBounds g i = (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ i := by
  induction i generalizing g with
  | zero => simp [pown_zero, mul_one]
  | succ i ih =>
    simp [ih, step_difference]
    rw [mul_assoc, pown_succ_left]

variable (U) in
theorem lowerBound_range'' (g: Cut U)
  (i j: ℕ) : lowerBounds g j - lowerBounds g i < (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ i := by
  rw [sub_eq_add_neg]
  apply lt_of_lt_of_eq
  apply add_lt_add_right
  apply lowerBound_lt_upperBound (j := i)
  rw [←sub_eq_add_neg, difference]

variable (U) in
theorem lowerBound_range' (g: Cut U)
  (i j: ℕ) (hi: i ≤ j) : ‖lowerBounds g i - lowerBounds g j‖ < (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ i := by
  rw [norm_sub_comm, norm_of_nonneg _ (by
    rw [le_sub_iff_add_le, zero_add]
    apply lowerBounds_monotone
    assumption)]
  apply lowerBound_range''

variable (U) in
theorem lowerBound_range (g: Cut U) (i j: ℕ) : ‖lowerBounds g i - lowerBounds g j‖ < (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ (i ⊓ j) := by
  rcases le_total i j
  · rw [min_eq_left]; apply lowerBound_range'
    assumption
    assumption
  · rw [min_eq_right, norm_sub_comm]; apply lowerBound_range'
    assumption
    assumption

variable (U) in
theorem upperBound_range'' (g: Cut U)
  (i j: ℕ) : upperBounds g i - upperBounds g j < (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ i := by
  rw [sub_eq_add_neg]
  apply lt_of_lt_of_eq
  apply add_lt_add_left
  apply neg_lt_neg
  apply lowerBound_lt_upperBound (i := i)
  rw [←sub_eq_add_neg, difference]

variable (U) in
theorem upperBound_range' (g: Cut U)
  (i j: ℕ) (hi: i ≤ j) : ‖upperBounds g i - upperBounds g j‖ < (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ i := by
  rw [norm_of_nonneg _ (by
    rw [le_sub_iff_add_le, zero_add]
    apply upperBounds_antitone
    assumption)]
  apply upperBound_range''

variable (U) in
theorem upperBound_range (g: Cut U) (i j: ℕ) : ‖upperBounds g i - upperBounds g j‖ < (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ (i ⊓ j) := by
  rcases le_total i j
  · rw [min_eq_left]; apply upperBound_range'
    assumption
    assumption
  · rw [min_eq_right, norm_sub_comm]; apply upperBound_range'
    assumption
    assumption

variable (U) in
theorem bounds_range (g: Cut U) (i j: ℕ) : upperBounds g i - lowerBounds g j ≤ (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ (i ⊓ j) := by
  apply le_trans
  apply sub_le_sub
  apply upperBounds_antitone
  apply min_le_left _ j
  apply lowerBounds_monotone
  apply min_le_right i
  rw [difference]

def of_lowerBound (g: Cut U) : ℝ where
  toCauchy := CauchySeq.Completion.mk {
    toSeq := lowerBounds g
    isCauchy := by
      intro ε ε_pos
      have : 0 < g.upper - g.lower := by
        rw [lt_sub_iff_add_lt, zero_add]
        exact g.lower_lt_upper
      have ⟨k, hk⟩ := eventually_half_pown_lt (ε /? (g.upper - g.lower)) <| by
        apply pos_div?
        assumption
        assumption
      dsimp at hk
      exists k; intro i j hi hj
      apply lt_trans
      apply lowerBound_range
      replace hk := hk (i ⊓ j) (by apply le_min <;> assumption)
      have := mul_lt_mul_of_pos_right _ _ hk (g.upper - g.lower) (by assumption)
      rwa [mul_comm, div?_mul_cancel] at this
  }
def of_upperBound (g: Cut U) : ℝ where
  toCauchy := CauchySeq.Completion.mk {
    toSeq := upperBounds g
    isCauchy := by
      intro ε ε_pos
      have : 0 < g.upper - g.lower := by
        rw [lt_sub_iff_add_lt, zero_add]
        exact g.lower_lt_upper
      have ⟨k, hk⟩ := eventually_half_pown_lt (ε /? (g.upper - g.lower)) <| by
        apply pos_div?
        assumption
        assumption
      dsimp at hk
      exists k; intro i j hi hj
      apply lt_trans
      apply upperBound_range
      replace hk := hk (i ⊓ j) (by apply le_min <;> assumption)
      have := mul_lt_mul_of_pos_right _ _ hk (g.upper - g.lower) (by assumption)
      rwa [mul_comm, div?_mul_cancel] at this
  }

theorem of_upperBound_eq_of_lowerBound (g: Cut U) : of_upperBound g = of_lowerBound g := by
  unfold of_lowerBound of_upperBound; congr 1; apply CauchySeq.Completion.sound
  intro ε ε_pos
  have : 0 < g.upper - g.lower := by
    rw [lt_sub_iff_add_lt, zero_add]
    exact g.lower_lt_upper
  have ⟨k, hk⟩ := eventually_half_pown_lt (ε /? (g.upper - g.lower)) <| by
    apply pos_div?
    assumption
    assumption
  dsimp at hk
  exists k; intro i j hi hj
  replace hk := hk (i ⊓ j) (by apply le_min <;> assumption)
  have := mul_lt_mul_of_pos_right _ _ hk (g.upper - g.lower) (by assumption)
  rw [mul_comm, div?_mul_cancel] at this
  apply lt_of_le_of_lt _ this
  clear this ε ε_pos hk
  show ‖upperBounds g i - lowerBounds g j‖ ≤ _
  rw [norm_of_nonneg _ (by
    rw [le_sub_iff_add_le, zero_add]
    apply le_of_lt; exact lowerBound_lt_upperBound g j i)]
  exact bounds_range U g i j

variable [LEM] (U)

def inf (hU: ∀x ∈ U, ∀y, x ≤ y -> y ∈ U) (a b: ℚ) (ha: a ∈ U.lowerBounds) (hb: b ∈ U) : { r: ℝ // (U.image ratCast).isGLB r } :=
  have : a ≤ b := by apply ha; assumption
  if h₁:a ∈ U then
    ⟨a, by
      rintro _ ⟨x, hx, rfl⟩
      apply ratCast_le_iff.mpr
      apply ha
      assumption, by
      intro x hx; apply hx
      apply Set.mem_image'
      assumption⟩
  else
  have : a ≠ b := by intro rfl; contradiction
  let g: Cut U := {
    lower := a
    upper := b
    closed_upwards := hU
    lower_lt_upper := by apply lt_of_le_of_ne <;> assumption
    lower_mem := h₁
    upper_mem := hb
  }
  {
    val := of_lowerBound g
    property := by
      apply And.intro
      · rintro _ ⟨x, hx, rfl⟩
        apply Real.le_of_pointwise_left
        intro i; apply ratCast_le_iff.mpr
        change lowerBounds g i ≤ x
        apply lowerBounds_mem'
        assumption
      · rw [←of_upperBound_eq_of_lowerBound g]
        intro x hx
        apply Real.le_of_pointwise_right
        intro i; apply hx
        apply Set.mem_image'
        apply upperBounds_mem
  }

def sup (hU: ∀x ∈ U, ∀y, y ≤ x -> y ∈ U) (a b: ℚ) (ha: a ∈ U) (hb: b ∈ U.upperBounds) : { r: ℝ // (U.image ratCast).isLUB r } :=
  have : a ≤ b := by apply hb; assumption
  if h₁:b ∈ U then
    ⟨b, by
      rintro _ ⟨x, hx, rfl⟩
      apply ratCast_le_iff.mpr
      apply hb
      assumption, by
      intro x hx; apply hx
      apply Set.mem_image'
      assumption⟩
  else
  have : a ≠ b := by intro rfl; contradiction
  let : DecidablePred (· ∈ Uᶜ) := fun x => inferInstanceAs (Decidable (¬x ∈ U))
  let g: Cut Uᶜ := {
    lower := a
    upper := b
    closed_upwards := by
      intro x hx y h hy
      apply hx; apply hU <;> assumption
    lower_lt_upper := by apply lt_of_le_of_ne <;> assumption
    lower_mem := by simpa only [Set.mem_scompl, Decidable.not_not]
    upper_mem := h₁
  }
  {
    val := of_upperBound g
    property := by
      apply And.intro
      · rintro _ ⟨x, hx, rfl⟩
        apply Real.le_of_pointwise_right
        intro i; apply ratCast_le_iff.mpr
        apply upperBounds_mem'
        intro y hy
        rw [←not_lt]
        intro h; apply hy; apply hU
        assumption
        apply le_of_lt; assumption
      · rw [of_upperBound_eq_of_lowerBound g]
        intro x hx
        apply Real.le_of_pointwise_left
        intro i; apply hx
        apply Set.mem_image'
        rw [←Decidable.not_not (p := (_ ∈ U)), ←Set.mem_scompl]
        apply lowerBounds_mem
  }

public protected def qsInf (hU: ∀x ∈ U, ∀y, x ≤ y -> y ∈ U) (a b: ℚ) (ha: a ∈ U.lowerBounds) (hb: b ∈ U) : ℝ :=
  inf U hU a b ha hb

public protected def qsSup (hU: ∀x ∈ U, ∀y, y ≤ x -> y ∈ U) (a b: ℚ) (ha: a ∈ U) (hb: b ∈ U.upperBounds) : ℝ :=
  sup U hU a b ha hb

public protected theorem qsInf_spec (hU: ∀x ∈ U, ∀y, x ≤ y -> y ∈ U) (a b: ℚ) (ha: a ∈ U.lowerBounds) (hb: b ∈ U) : (U.image ratCast).isGLB (Real.qsInf U hU a b ha hb) :=
  (inf U hU a b ha hb).property

public protected theorem qsSup_spec (hU: ∀x ∈ U, ∀y, y ≤ x -> y ∈ U) (a b: ℚ) (ha: a ∈ U) (hb: b ∈ U.upperBounds) : (U.image ratCast).isLUB (Real.qsSup U hU a b ha hb) :=
  (sup U hU a b ha hb).property
