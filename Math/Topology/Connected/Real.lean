module

public import Math.Data.Real.Lattice
public import Math.Topology.Connected.Defs
public import Math.Topology.MetricSpace.Defs

import Math.Data.Set.Basic

namespace Math

open TopologicalSpace

variable [LEM]

/-- https://proofwiki.org/wiki/Subset_of_Real_Numbers_is_Interval_iff_Connected -/
public theorem Real.connected_of_interval {s: Set ℝ} (h: Set.IsInterval s) : IsConnectedOn s := by
  suffices ∀(A B: Set ℝ) (hA: IsOpen ℝ A) (hB: IsOpen ℝ B) (a b: ℝ) (ha: a ∈ A) (hb: b ∈ B) (h: a < b) (inter: ∀x ∈ s, x ∉ A ∩ B) (union: A ∪ B = s), False by
    intro ⟨A, B, open_a, open_b, ⟨a, ha⟩, ⟨b, hb⟩, hinter, hunion⟩
    rcases lt_connected a b with h | h | h
    · apply this A B _ _ a b
      any_goals assumption
      · sorry
      · sorry
        -- exact this A B open_a open_b a b ha hb h hinter hunion
    · subst b
      apply hinter a
      rw [←hunion]; right; assumption
      apply And.intro <;> assumption
    · apply this B A _ _ b a
      any_goals assumption
      · intro x hx ; rw [Set.inter_comm]; exact hinter x hx
      · rwa [Set.union_comm]
      · sorry
      · sorry
        -- exact this A B open_a open_b a b ha hb h hinter hunion
  intro A B open_a open_b a b ha hb a_lt_b hinter rfl
  let A' := A ∩ Set.Icc a b
  let B' := B ∩ Set.Icc a b

  have sub : Set.Icc a b ⊆ A ∪ B := by
    intro x hx
    apply h a b
    left; assumption
    right; assumption
    exact hx.left
    exact hx.right

  have : A' ∪ B' = Set.Icc a b := by
    simp [A', B']; rw [←Set.inter_distrib_union_right, Set.inter_eq_right]
    assumption

  have closed_a₀ : IsClosed (A ∪ B: Set _) (A.preimage Subtype.val) := by
    change IsOpen (A ∪ B: Set _) (Set.preimage Subtype.val Aᶜ)
    refine ⟨B, ?_, ?_⟩
    · exact open_b
    · ext ⟨x, hx⟩
      simp; apply Iff.intro
      intro hb ha ; apply hinter _ hx; apply And.intro <;> assumption
      intro ha; cases hx; contradiction; assumption
  have closed_b₀ : IsClosed (A ∪ B: Set _) (B.preimage Subtype.val) := by
    change IsOpen (A ∪ B: Set _) (Set.preimage Subtype.val Bᶜ)
    refine ⟨A, ?_, ?_⟩
    · exact open_a
    · ext ⟨x, hx⟩
      simp; apply Iff.intro
      intro hb ha ; apply hinter _ hx; apply And.intro <;> assumption
      intro ha; cases hx; assumption; contradiction

  have closed_a₁ : IsClosed (Set.Icc a b) (A.preimage Subtype.val) := by
    change IsOpen (Set.Icc a b) (Set.preimage Subtype.val Aᶜ)
    refine ⟨B, ?_, ?_⟩
    · exact open_b
    · ext ⟨x, hx⟩
      simp; apply Iff.intro
      intro hb ha ; apply hinter _ (sub _ hx); apply And.intro <;> assumption
      intro ha; cases (sub _ hx); contradiction; assumption
  have closed_b₁ : IsClosed (Set.Icc a b) (B.preimage Subtype.val) := by
    change IsOpen (Set.Icc a b) (Set.preimage Subtype.val Bᶜ)
    refine ⟨A, ?_, ?_⟩
    · exact open_a
    · ext ⟨x, hx⟩
      simp; apply Iff.intro
      intro hb ha ; apply hinter _ (sub _ hx); apply And.intro <;> assumption
      intro ha; cases (sub _ hx); assumption; contradiction

  have closed_a : IsClosed ℝ A := sorry
  have closed_b : IsClosed ℝ B := sorry

  have b_nonempty : B'.Nonempty := ⟨b, hb, le_of_lt a_lt_b, le_refl b⟩
  have b_bounded : a ∈ B'.lowerBounds := by intro x ⟨x_in_b, a_le_x, x_le_b⟩; assumption
  let b' := ⨅ B'

  let A'' := A ∩ Set.Icc a b'

  have a_nonempty : A''.Nonempty := ⟨a, ha, le_refl a, by
    change a ≤ b'; apply le_csInf
    assumption; assumption⟩
  have a_bounded_above : b' ∈ A''.upperBounds := by intro x ⟨_, _, _⟩; assumption

  let a' := ⨆ A''

  have b'_mem : b' ∈ B' := by sorry
  have a'_mem : a' ∈ A'' := by sorry

  have : a' < b' := by
    rw [←not_le]; intro g
    have := csSup_isLUB A'' a_nonempty ⟨_, a_bounded_above⟩
    have := le_antisymm g (this.right b' a_bounded_above)
    rw [←this] at a'_mem
    exact hinter _ (.inr b'_mem.left) ⟨a'_mem.left, b'_mem.left⟩
  sorry

public instance : IsConnectedSpace ℝ where
  isConnected := Real.connected_of_interval Set.IsInterval.top
