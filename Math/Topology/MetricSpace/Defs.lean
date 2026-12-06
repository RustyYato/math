module

public import Math.Topology.Defs
public import Math.Data.Real.Defs

import Math.Algebra.Field.Order.Lemmas
import Math.Algebra.Field.Defs.Lemmas
import Math.Algebra.Norm.Lemmas

namespace Math

public class Metric (α: Type*) where
  dist : α -> α -> ℝ

export Metric (dist)

public class IsLawfulMetric (α: Type*) [Metric α] where
  dist_self (a: α) : dist a a = 0
  of_dist_eq_zero {a b: α} : dist a b = 0 -> a = b
  nonneg_dist (a b: α) : 0 ≤ dist a b
  dist_comm (a b: α) : dist a b = dist b a
  dist_le_dist_add_dist (a b x: α) : dist a b ≤ dist a x + dist x b

export IsLawfulMetric (
  dist_self
  of_dist_eq_zero
  nonneg_dist
  dist_comm
  dist_le_dist_add_dist
)

public def Ball [Metric α] (x: α) (r: ℝ) : Set α where
  Mem y := dist x y < r

namespace Ball

variable [Metric α]

public theorem mem_ball_iff {c: α} {r: ℝ} : ∀{x}, x ∈ Ball c r ↔ dist c x < r := Iff.rfl

public theorem ball_sub {c: α} {r s: ℝ} (h: r ≤ s) : Ball c r ⊆ Ball c s := by
  intro x hx; exact lt_of_lt_of_le hx h

variable [IsLawfulMetric α]

end Ball

namespace IsLawfulMetric

public instance [Metric α] [Metric β] : Metric (α × β) where
  dist a b := dist a.1 b.1 + dist a.2 b.2

theorem prod_dist [Metric α] [Metric β] (a b: α × β) : dist a b = dist a.1 b.1 + dist a.2 b.2 := rfl

variable [Metric α] [IsLawfulMetric α] [Metric β] [IsLawfulMetric β]

variable [LEM]

public instance : IsLawfulMetric (α × β) where
  dist_self a := by rw [prod_dist, dist_self, dist_self, add_zero]
  of_dist_eq_zero {a b} h := by
    rw [prod_dist] at h
    suffices dist a.fst b.fst = 0 by
      ext <;> apply of_dist_eq_zero
      assumption; rwa [this, zero_add] at h
    rcases lt_connected (dist a.fst b.fst) 0 with g | h | g
    · nomatch not_le_of_lt g (nonneg_dist _ _)
    · assumption
    · rw [←h] at g; exfalso; apply not_le_of_lt g
      apply le_add_right
      apply nonneg_dist
  nonneg_dist a b := by apply nonneg_add <;> apply nonneg_dist
  dist_comm a b := by rw [prod_dist, prod_dist, dist_comm, dist_comm a.snd]
  dist_le_dist_add_dist a b x := by
    iterate 3 rw [prod_dist]
    rw [add_comm_add]
    apply add_le_add <;> apply dist_le_dist_add_dist

end IsLawfulMetric

namespace Topology

variable [LEM]

@[expose] public def metricSpace (α: Type*) [Metric α] [IsLawfulMetric α] : Topology α where
  OpenSets := { Mem s := ∀x ∈ s, ∃δ, 0 < δ ∧ Ball x δ ⊆ s }
  open_top x hx := by
    exists 1; apply And.intro (zero_lt_one _)
    apply Set.sub_top
  open_sUnion := by
    intro U hU x ⟨u, hu, hx⟩
    have ⟨δ, δ_pos, h⟩ := hU u hu x hx
    refine ⟨δ, δ_pos, ?_⟩
    apply Set.sub_trans h
    intro x hu; exists u
  open_inter a b ha hb := by
    intro c ⟨cha, chb⟩
    have ⟨δ₀, δ₀_pos, h₀⟩ := ha c cha; clear cha ha
    have ⟨δ₁, δ₁_pos, h₁⟩ := hb c chb; clear chb hb
    refine ⟨δ₀ ⊓ δ₁, ?_, ?_⟩
    · apply lt_min <;> assumption
    · intro x h; apply And.intro
      apply h₀; apply Ball.ball_sub _ _ h
      apply min_le_left
      apply h₁; apply Ball.ball_sub _ _ h
      apply min_le_right

public theorem ball_open [Metric α] [IsLawfulMetric α] (c: α) (r: ℝ) : Ball c r ∈ (metricSpace α).OpenSets := by
  intro s hs
  exists r - dist c s; apply And.intro
  · rwa [lt_sub_iff_add_lt, zero_add]
  · intro x hx
    simp [Ball.mem_ball_iff] at *
    rw [lt_sub_iff_add_lt] at hx
    apply lt_of_le_of_lt _ hx
    rw [add_comm]
    apply dist_le_dist_add_dist

variable (α β: Type*) [Metric α] [IsLawfulMetric α] [Metric β] [IsLawfulMetric β]

public theorem metricSpace_prod : (metricSpace α).prod (metricSpace β) = metricSpace (α × β) := by
  ext s; apply Iff.intro
  · intro h; replace h := mem_inf.mp h
    apply of_generate_map _ _ h
    intro u hu; show u ∈ _; rcases hu with hu | hu
    all_goals
      intro c hc; simp at hu
      obtain ⟨s, hs, rfl⟩ := hu
      have ⟨δ, δ_pos, ball_sub⟩ := hs _ hc
      refine ⟨δ, δ_pos, ?_⟩
      intro x hx
      simp; apply ball_sub
      simp [Ball.mem_ball_iff] at *
      apply lt_of_le_of_lt _ hx
      rw [IsLawfulMetric.prod_dist]
    · apply le_add_right
      apply nonneg_dist
    · apply le_add_left
      apply nonneg_dist
  · intro hs; apply mem_inf.mpr
    let B : Set (Set (α × β)) := {
      Mem x := x ⊆ s ∧ ∃(u: Set α) (v: Set β),
        x = Set.preimage Prod.fst u ∩ Set.preimage Prod.snd v ∧
        u ∈ (metricSpace α).OpenSets ∧
        v ∈ (metricSpace β).OpenSets
    }
    rw [show s = ⋃ B from ?_]
    · apply open_sUnion
      rintro _ ⟨sub, u, v, rfl, hu, hv⟩
      apply open_inter
      · apply generate_of; left
        apply open_preimage _ (metricSpace α) Prod.fst
        assumption
      · apply generate_of; right
        apply open_preimage _ (metricSpace β) Prod.snd
        assumption
    · ext ⟨a, b⟩
      symm; apply Iff.intro
      · rintro ⟨_, ⟨sub, u, v, rfl, hu, hv⟩, h⟩
        apply sub; assumption
      · intro h
        have ⟨δ, δ_pos, ball_sub⟩ := hs _ h
        let sa := (Ball a (δ /? (2: ℕ)))
        let sb := (Ball b (δ /? (2: ℕ)))
        refine ⟨_, ⟨?_, sa, sb, rfl, ?_, ?_⟩, ?_⟩
        · intro x ⟨ha, hb⟩; dsimp at hb
          apply ball_sub
          simp [sa, sb, Ball.mem_ball_iff, IsLawfulMetric.prod_dist] at *
          apply lt_of_lt_of_eq
          apply add_lt_add <;> assumption
          rw [half_add_half]
        · apply ball_open
        · apply ball_open
        · apply And.intro
          all_goals
          · apply Ball.mem_ball_iff.mpr
            rw [dist_self]; apply pos_half; assumption

end Topology

namespace Real

public instance : Metric ℝ where
  dist a b := ‖a - b‖

public theorem dist_eq (a b: ℝ) : dist a b = ‖a - b‖ := rfl

public instance : IsLawfulMetric ℝ where
  dist_self a := by rw [dist_eq, sub_self, norm_zero]
  of_dist_eq_zero {a b} h := sub_eq_zero.mp (of_norm_eq_zero h)
  nonneg_dist _ _ := nonneg_norm _
  dist_comm a b := by rw [dist_eq, dist_eq, norm_sub_comm]
  dist_le_dist_add_dist {a b x} := by
    iterate 3 rw [dist_eq]
    apply flip le_trans
    apply norm_add_le_add_norm
    rw [sub_add_assoc, ←add_sub_assoc, neg_add_cancel,
      zero_sub, sub_eq_add_neg]

public instance [LEM] : TopologicalSpace ℝ := ⟨Topology.metricSpace ℝ⟩

end Real
