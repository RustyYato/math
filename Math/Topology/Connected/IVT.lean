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
  (U: Set α) (hU: (Set.Icc (f a) (f b) |>.preimage f) ⊆ U)
  (hα: tα.IsConnected U)
  : ∃x, f x = target := by
  apply LEM.byContradiction
  intro h; simp at h
  replace le_target : f a < target := lt_of_le_of_ne le_target (h _)
  replace target_le : target < f b := lt_of_le_of_ne target_le (Ne.symm (h _))
  apply hα
  refine ⟨U ∩ (Set.Iio target).preimage f, U ∩ (Set.Ioi target).preimage f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exists (Set.Iio target).preimage f
    apply And.intro
    apply open_preimage tα (order β) f
    apply generate_of
    apply OpenRays.down target
    ext ⟨x, hx⟩; simp [hx]
  · exists (Set.Ioi target).preimage f
    apply And.intro
    apply open_preimage tα (order β) f
    apply generate_of
    apply OpenRays.up target
    ext ⟨x, hx⟩; simp [hx]
  · exists a
    apply And.intro
    apply hU; apply And.intro
    apply le_refl
    apply le_of_lt
    apply lt_trans le_target target_le
    assumption
  · exists b
    apply And.intro
    apply hU; apply And.intro
    apply le_of_lt
    apply lt_trans le_target target_le
    apply le_refl
    assumption
  · intro x hx ⟨ha, hb⟩; dsimp at ha hb
    exact lt_irrefl (lt_trans ha.right hb.right)
  · ext x; simp
    apply Iff.intro
    · intro h; rcases h with ⟨h, g⟩ | ⟨h, g⟩
      assumption
      assumption
    · intro
      rcases lt_connected (f x) target with h | eq | h
      · left; apply And.intro
        assumption; assumption
      · nomatch h _ eq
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
  (U: Set α) (hU: (Set.Icc (f a) (f b) |>.preimage f) ⊆ U)
  (hα: IsConnectedOn U)
  : ∃x, f x = target := by
  unfold IsContinuous at hf
  unfold IsConnectedOn at hα
  rw [eq_order_topology (α := β)] at *
  apply Topology.intermediate_value_theorem toTopology <;>
  assumption

public theorem IVT
  [LEM] [LE β] [LT β] [IsLinearOrder β]
  [TopologicalSpace α] [TopologicalSpace β]
  [IsConnectedSpace α] [IsOrderTopology β]
  (f: α -> β) (hf: IsContinuous f)
  (a b: α) (target: β)
  (le_target: f a ≤ target)
  (target_le: target ≤ f b)
  : ∃x, f x = target := by
  apply intermediate_value_theorem (U := ⊤)
  assumption
  assumption
  assumption
  apply Set.sub_top
  apply IsConnectedSpace.isConnected
