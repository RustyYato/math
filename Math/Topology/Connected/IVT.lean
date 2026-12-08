module

public import Math.Topology.Connected.Defs
public import Math.Topology.Order

namespace Math

namespace Topology

public theorem intermediate_value_theorem
  [LEM]
  (tα: Topology α)
  (β: Type*) [LE β] [LT β] [IsLinearOrder β]
  (f: α -> β) (hf: tα.IsContinuous (order β) f)
  (a b: α) (target: β)
  (le_target: f a ≤ target)
  (target_le: target ≤ f b)
  (hα: tα.IsConnected (Set.Icc (f a) (f b) |>.preimage f))
  : ∃x, f x = target := by
  apply LEM.byContradiction
  intro h; simp at h
  replace le_target : f a < target := lt_of_le_of_ne le_target (h _)
  replace target_le : target < f b := lt_of_le_of_ne target_le (Ne.symm (h _))
  apply hα
  refine ⟨(Set.Ico (f a) target).preimage f, (Set.Ioc target (f b)).preimage f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exists (Set.Iio target).preimage f
    apply And.intro
    apply open_preimage tα (order β) f
    apply generate_of
    apply OpenRays.down target
    ext ⟨x, hx⟩; simp
    apply Iff.intro
    · intro h; apply And.intro
      exact hx.left; assumption
    · intro h; exact h.right
  · exists (Set.Ioi target).preimage f
    apply And.intro
    apply open_preimage tα (order β) f
    apply generate_of
    apply OpenRays.up target
    ext ⟨x, hx⟩; simp
    apply Iff.intro
    · intro h; apply And.intro
      assumption; exact hx.right
    · intro h; exact h.left
  · exists a
    apply And.intro
    apply le_refl
    assumption
  · exists b
    apply And.intro
    assumption
    apply le_refl
  · intro x hx ⟨ha, hb⟩; dsimp at ha hb
    exact lt_irrefl (lt_trans ha.right hb.left)
  · ext x; simp
    apply Iff.intro
    · rintro ⟨h, g⟩
      apply And.intro
      assumption; apply le_of_lt; apply lt_trans <;> assumption
      rename_i h; obtain ⟨_, h⟩ := h
      apply And.intro _ h
      apply le_of_lt; apply lt_trans <;> assumption
    · intro ⟨h, g⟩
      rcases lt_connected (f x) target with h | eq | h
      · left; apply And.intro
        assumption; assumption
      · clear h; nomatch h _ eq
      · right; apply And.intro
        assumption; assumption

end Topology

open TopologicalSpace

public theorem intermediate_value_theorem
  [LEM]
  [LE β] [LT β] [IsLinearOrder β]
  [TopologicalSpace α] [TopologicalSpace β]
  [IsOrderTopology β]
  (f: α -> β) (hf: IsContinuous f)
  (a b: α) (target: β)
  (le_target: f a ≤ target)
  (target_le: target ≤ f b)
  (h: IsConnectedOn ((Set.Icc (f a) (f b)).preimage f))
  : ∃x, f x = target := by
  unfold IsContinuous at hf
  unfold IsConnectedOn at h
  rw [eq_order_topology (α := β)] at *
  apply Topology.intermediate_value_theorem toTopology <;>
  assumption
