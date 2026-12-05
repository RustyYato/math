module

public import Math.Data.Real.Defs
public import Math.Order.ConditionallyCompleteLattice.Defs

import Math.Logic.UniqueChoice
import Math.Algebra.Field.Order.Lemmas
import Math.Algebra.Norm.Lemmas
import Math.Algebra.Field.Defs.Lemmas

namespace Math.Real

noncomputable section

variable [LEM]

open Classical.UniqueChoice

structure Generator (U: Set ℝ) where
  lower: ℚ
  upper: ℚ
  lower_lt_upper: lower < upper
  lower_mem: (lower: ℝ) ∈ U.upperBounds.lowerBounds
  upper_mem: (upper: ℝ) ∈ U.upperBounds

protected def Generator.midpoint (g: Generator U) : ℚ := midpoint g.lower g.upper

def Generator.step_up (g: Generator U) (hm: (g.midpoint: ℝ) ∈ U.upperBounds.lowerBounds) : Generator U where
  lower := g.midpoint
  upper := g.upper
  lower_lt_upper := midpoint_lt g.lower_lt_upper
  lower_mem := hm
  upper_mem := g.upper_mem

def Generator.step_down (g: Generator U) (hm: (g.midpoint: ℝ) ∈ U.upperBounds) : Generator U where
  lower := g.lower
  upper := g.midpoint
  lower_lt_upper := lt_midpoint g.lower_lt_upper
  lower_mem := g.lower_mem
  upper_mem := hm

def Generator.step (g: Generator U) : Generator U :=
  if hm:(g.midpoint: ℝ) ∈ U.upperBounds then
    g.step_down hm
  else
    g.step_up <| by
      intro r hr; rw [←not_lt]; intro h
      apply hm
      intro x hx
      apply le_trans; apply hr
      assumption
      apply le_of_lt; assumption

def generate {U: Set ℝ} (g: Generator U) : ℕ -> ℚ × ℚ
| 0 => (g.lower, g.upper)
| i + 1 => generate g.step i

def lowerBounds {U: Set ℝ} (g: Generator U) (i: ℕ) : ℚ :=
  (generate g i).fst

def upperBounds {U: Set ℝ} (g: Generator U) (i: ℕ) : ℚ :=
  (generate g i).snd

@[simp] theorem lowerBounds_zero
  {U: Set ℝ} (g: Generator U) :
  lowerBounds g 0 = g.lower := rfl
@[simp] theorem lowerBounds_succ
  {U: Set ℝ} (g: Generator U) i :
  lowerBounds g (i + 1) = lowerBounds g.step i := rfl

@[simp] theorem upperBounds_zero
  {U: Set ℝ} (g: Generator U) :
  upperBounds g 0 = g.upper := rfl
@[simp] theorem upperBounds_succ
  {U: Set ℝ} (g: Generator U) i :
  upperBounds g (i + 1) = upperBounds g.step i := rfl

theorem lower_le_step (g: Generator U) : g.lower ≤ g.step.lower := by
  unfold Generator.step
  split;
  rfl; apply le_of_lt
  apply lt_midpoint g.lower_lt_upper

theorem step_le_upper (g: Generator U) : g.step.upper ≤ g.upper := by
  unfold Generator.step
  split;
  apply le_of_lt
  apply midpoint_lt g.lower_lt_upper
  rfl

theorem lowerBounds_monotone
  {U: Set ℝ} (g: Generator U)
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
  {U: Set ℝ} (g: Generator U)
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

theorem lowerBounds_mem (g: Generator U) (i: ℕ) :
  (lowerBounds g i: ℝ) ∈ U.upperBounds.lowerBounds := by
  induction i generalizing g with
  | zero => exact g.lower_mem
  | succ g ih => apply ih
theorem upperBounds_mem (g: Generator U) (i: ℕ) :
  (upperBounds g i: ℝ) ∈ U.upperBounds := by
  induction i generalizing g with
  | zero => exact g.upper_mem
  | succ g ih => apply ih

theorem lowerBound_lt_upperBound {U: Set ℝ} (g: Generator U) (i j: ℕ) : lowerBounds g i < upperBounds g j := by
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

theorem step_difference (g: Generator U) : g.step.upper - g.step.lower = (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) := by
  unfold Generator.step
  split
  · unfold Generator.step_down Generator.midpoint midpoint; dsimp
    rw [div?_eq_mul_inv?, add_mul, add_comm, add_sub_assoc,
      sub_mul, ←neg_sub, ←sub_eq_add_neg]
    rw (occs := [1]) [←mul_one g.lower, ←mul_sub]
    rfl
  · unfold Generator.step_up Generator.midpoint midpoint; dsimp
    rw [div?_eq_mul_inv?, add_mul, add_comm,
      sub_eq_add_neg, ←neg_add_neg,
      ←add_assoc, ←sub_eq_add_neg,
      ←sub_eq_add_neg,
      sub_mul]
    rw (occs := [1]) [←mul_one g.upper, ←mul_sub]
    rfl

theorem difference {U: Set ℝ} (g: Generator U) (i: ℕ) : upperBounds g i - lowerBounds g i = (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ i := by
  induction i generalizing g with
  | zero => simp [pown_zero, mul_one]
  | succ i ih =>
    simp [ih, step_difference]
    rw [mul_assoc, pown_succ_left]

theorem lowerBound_range'' (U: Set ℝ) (g: Generator U)
  (i j: ℕ) : lowerBounds g j - lowerBounds g i < (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ i := by
  rw [sub_eq_add_neg]
  apply lt_of_lt_of_eq
  apply add_lt_add_right
  apply lowerBound_lt_upperBound (j := i)
  rw [←sub_eq_add_neg, difference]

theorem lowerBound_range' (U: Set ℝ) (g: Generator U)
  (i j: ℕ) (hi: i ≤ j) : ‖lowerBounds g i - lowerBounds g j‖ < (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ i := by
  rw [norm_sub_comm, norm_of_nonneg _ (by
    rw [le_sub_iff_add_le, zero_add]
    apply lowerBounds_monotone
    assumption)]
  apply lowerBound_range''

theorem lowerBound_range (U: Set ℝ) (g: Generator U) (i j: ℕ) : ‖lowerBounds g i - lowerBounds g j‖ < (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ (i ⊓ j) := by
  rcases le_total i j
  · rw [min_eq_left]; apply lowerBound_range'
    assumption
    assumption
  · rw [min_eq_right, norm_sub_comm]; apply lowerBound_range'
    assumption
    assumption

theorem upperBound_range'' (U: Set ℝ) (g: Generator U)
  (i j: ℕ) : upperBounds g i - upperBounds g j < (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ i := by
  rw [sub_eq_add_neg]
  apply lt_of_lt_of_eq
  apply add_lt_add_left
  apply neg_lt_neg
  apply lowerBound_lt_upperBound (i := i)
  rw [←sub_eq_add_neg, difference]

theorem upperBound_range' (U: Set ℝ) (g: Generator U)
  (i j: ℕ) (hi: i ≤ j) : ‖upperBounds g i - upperBounds g j‖ < (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ i := by
  rw [norm_of_nonneg _ (by
    rw [le_sub_iff_add_le, zero_add]
    apply upperBounds_antitone
    assumption)]
  apply upperBound_range''

theorem upperBound_range (U: Set ℝ) (g: Generator U) (i j: ℕ) : ‖upperBounds g i - upperBounds g j‖ < (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ (i ⊓ j) := by
  rcases le_total i j
  · rw [min_eq_left]; apply upperBound_range'
    assumption
    assumption
  · rw [min_eq_right, norm_sub_comm]; apply upperBound_range'
    assumption
    assumption

theorem bounds_range (U: Set ℝ) (g: Generator U) (i j: ℕ) : upperBounds g i - lowerBounds g j ≤ (g.upper - g.lower) * ((2: ℕ)⁻¹?: ℚ) ^ (i ⊓ j) := by
  apply le_trans
  apply sub_le_sub
  apply upperBounds_antitone
  apply min_le_left _ j
  apply lowerBounds_monotone
  apply min_le_right i
  rw [difference]

def of_lowerBound (g: Generator U) : ℝ where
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
def of_upperBound (g: Generator U) : ℝ where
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

theorem of_upperBound_eq_of_lowerBound (g: Generator U) : of_upperBound g = of_lowerBound g := by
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

theorem exists_sup (U: Set ℝ) (hU: U.Nonempty) (ub: U.boundedAbove) : ∃r, U.isLUB r := by
  obtain ⟨a, ha⟩ := hU
  obtain ⟨b, hb⟩ := ub
  have : a ≤ b := by apply hb; assumption
  rcases (lt_or_eq_of_le this).symm with h | h
  subst b; exists a; apply And.intro
  assumption; intro x hx; apply hx; assumption
  clear this
  have ⟨qa, hqa⟩ := exists_rat_lt a
  have ⟨qb, hqb⟩ := exists_rat_gt b
  let g: Generator U := {
    lower := qa
    upper := qb
    lower_lt_upper := by
      rw [←ratCast_lt_iff]
      apply lt_trans hqa
      apply lt_trans h
      assumption
    lower_mem := by
      intro r hr; apply le_trans
      apply le_of_lt hqa
      apply hr; assumption
    upper_mem := by
      intro r hr; apply le_trans _ (le_of_lt hqb)
      apply hb; assumption
  }
  exists of_upperBound g
  apply And.intro
  · intro x hx
    apply Real.le_of_pointwise_right
    intro i
    apply upperBounds_mem
    assumption
  · rw [of_upperBound_eq_of_lowerBound g]
    intro x hx
    apply Real.le_of_pointwise_left
    intro i; apply lowerBounds_mem
    assumption
theorem exists_unique_sup (U: Set ℝ) (hU: U.Nonempty) (ub: U.boundedAbove) : exists_unique fun r => U.isLUB r := by
  obtain ⟨r, hr⟩ := exists_sup U hU ub
  exists r; apply And.intro hr
  intro x hx
  apply le_antisymm
  apply hr.right
  exact hx.left
  apply hx.right
  exact hr.left

public def sSup (U: Set ℝ) : ℝ :=
  if h:U.Nonempty ∧ U.boundedAbove then
    Classical.unique_choose (exists_unique_sup _ h.left h.right)
  else
    0

public def sInf (U: Set ℝ) : ℝ :=
  sSup U.lowerBounds

public instance : SupSet ℝ where
  sSup := sSup

public instance : InfSet ℝ where
  sInf := sInf

theorem sSup_isLUB (U: Set ℝ) (hU: U.Nonempty) (ub: U.boundedAbove) : U.isLUB (⨆ U) := by
  show U.isLUB (sSup _)
  unfold sSup
  rw [dite_eq_left ⟨hU, ub⟩]
  apply Classical.unique_choose_spec

instance : IsConditionalSupLattice ℝ where
  le_csSup := by
    intro U hU r hr
    apply (sSup_isLUB U ⟨r, hr⟩ hU).left
    assumption
  csSup_le := by
    intro U hU r hr
    apply (sSup_isLUB U hU ⟨r, hr⟩).right
    assumption

public instance : IsConditionallyCompleteLattice ℝ where
  le_csInf := by
    intro U hU r hr
    apply le_csSup
    obtain ⟨x, hx⟩ := hU
    exists x; intro y hy
    apply hy; assumption
    assumption
  csInf_le := by
    intro U hU r hr
    apply csSup_le
    assumption
    intro x hx
    apply hx; assumption

-- theorem equiv_nonempty (s: CauchySeq.Completion ℝ ℝ) : ((Set.Iio s).preimage CauchySeq.Completion.const).Nonempty := by
--   have ⟨r, hr⟩ := s.norm_bounded
--   exists -r
--   change -CauchySeq.Completion.const r < s
--   rw [←neg_lt_neg_iff, neg_neg]
--   apply lt_of_le_of_lt _ hr
--   rw [←norm_neg]
--   apply le_abs
-- theorem equiv_bounded_above (s: CauchySeq.Completion ℝ ℝ) : ((Set.Iio s).preimage CauchySeq.Completion.const).boundedAbove := by
--   have ⟨r, hr⟩ := s.norm_bounded
--   exists r
--   intro x hx
--   apply CauchySeq.Completion.const_le_const_iff.mpr
--   apply le_trans
--   apply le_of_lt hx
--   apply le_trans _ (le_of_lt hr)
--   apply le_abs

-- instance : HasChar (CauchySeq.Completion ℝ ℝ) 0 :=
--   HasChar.of_ring_emb {
--     CauchySeq.Completion.constHom with
--     injective := CauchySeq.Completion.const_inj'
--   }

-- def equiv : ℝ ≃ (CauchySeq.Completion ℝ ℝ) where
--   toFun := CauchySeq.Completion.const
--   invFun s := ⨆ (Set.Iio s).preimage CauchySeq.Completion.const
--   rightInv r := by
--     dsimp; rw [show
--       Set.preimage CauchySeq.Completion.const (Set.Iio (CauchySeq.Completion.const r)) =
--       Set.Iio r by
--         ext x; show CauchySeq.Completion.const x < CauchySeq.Completion.const r ↔ x < r
--         exact CauchySeq.Completion.const_lt_const_iff.symm]
--     apply (Set.Iio r).isLUB_unique
--     · apply csSup_isLUB
--       exists r - 1; show r - 1 < r; rw [sub_eq_add_neg, add_comm, add_lt_iff_lt_sub, sub_self, ←neg_zero]
--       apply neg_lt_neg; exact zero_lt_one _
--       exists r; intro x hx; apply le_of_lt; assumption
--     · apply And.intro; intro x hx; apply le_of_lt; assumption
--       intro x hx
--       rw [←not_lt]; intro h
--       exact not_lt.mpr (hx (midpoint x r) (midpoint_lt h)) (lt_midpoint h)
--   leftInv s := by
--     dsimp; symm; apply (Set.Iio s).isLUB_unique
--     · apply And.intro; intro x hx; apply le_of_lt; assumption
--       intro x hx
--       rw [←not_lt]; intro h
--       exact not_lt.mpr (hx (midpoint x s) (midpoint_lt h)) (lt_midpoint h)
--     · apply And.intro
--       · intro r r_lt_s
--         -- have := CauchySeq.lt_iff_pos_sub
--         sorry
--       · intro r hr
--         sorry

-- @[expose] public def bij_completion : Bijection ℝ (CauchySeq.Completion ℝ ℝ) where
--   toFun := CauchySeq.Completion.const
--   injective := by exact equiv.inj
--   surjective := by exact equiv.surj

-- public theorem IsLimit (s: CauchySeq.Completion ℝ ℝ) : ∃r: ℝ, CauchySeq.Completion.const r = s :=
--   bij_completion.surj s
