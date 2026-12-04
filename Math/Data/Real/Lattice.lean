module

public import Math.Data.Real.Defs
public import Math.Order.ConditionallyCompleteLattice.Defs

import Math.Logic.UniqueChoice

namespace Math

noncomputable section

variable [LEM]

open Classical.UniqueChoice

theorem exists_sup (U: Set ℝ) (hU: U.Nonempty) (ub: U.boundedAbove) : ∃r, U.isLUB r := by
  sorry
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
