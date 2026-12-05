module

public import Math.Topology.Defs
public import Math.Data.Real.Defs

import Math.Algebra.Norm.Lemmas

namespace Math

public class Metric (α: Type*) where
  dist : α -> α -> ℝ

export Metric (dist)

public class IsLawfulMetric (α: Type*) [Metric α] where
  dist_self (a: α) : dist a a = 0
  of_dist_eq_zero {a b: α} : dist a b = 0 -> a = b
  nonneg_dist {a b: α} : 0 ≤ dist a b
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

end Topology

namespace Real

public instance : Metric ℝ where
  dist a b := ‖a - b‖

public theorem dist_eq (a b: ℝ) : dist a b = ‖a - b‖ := rfl

public instance : IsLawfulMetric ℝ where
  dist_self a := by rw [dist_eq, sub_self, norm_zero]
  of_dist_eq_zero {a b} h := sub_eq_zero.mp (of_norm_eq_zero h)
  nonneg_dist := nonneg_norm _
  dist_comm a b := by rw [dist_eq, dist_eq, norm_sub_comm]
  dist_le_dist_add_dist {a b x} := by
    iterate 3 rw [dist_eq]
    apply flip le_trans
    apply norm_add_le_add_norm
    rw [sub_add_assoc, ←add_sub_assoc, neg_add_cancel,
      zero_sub, sub_eq_add_neg]

public instance [LEM] : TopologicalSpace ℝ := ⟨Topology.metricSpace ℝ⟩

end Real
