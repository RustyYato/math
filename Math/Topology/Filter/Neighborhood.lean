module

public import Math.Topology.Filter.Defs
public import Math.Topology.Defs

namespace Math

namespace Topology

@[expose] public def nbhd_of (t: Topology α) (s: Set α) : Filter α := Filter.generate (t.OpenSets.sep (s ⊆ ·))
@[expose] public def nbhd (t: Topology α) (a: α) : Filter α := t.nbhd_of {a}

public theorem nbhd_of_proper (t: Topology α) (s: Set α) : Filter.IsProper (t.nbhd_of s) := by
  exists ⊤
  apply Filter.generate_of
  apply And.intro
  apply open_top
  apply Set.sub_top
public theorem nbhd_proper (t: Topology α) (a: α) : Filter.IsProper (t.nbhd a) := nbhd_of_proper _ _

public theorem principal_le_nbhd_of (t: Topology α) (s: Set α) : Filter.principal s ≤ nbhd_of t s := by
  apply Filter.of_generate
  intro x hx; rw [Set.coe_mem, Filter.mem_principal]
  exact hx.right

end Topology

namespace TopologicalSpace

variable [TopologicalSpace α]

@[expose] public def nbhd_of (s: Set α) : Filter α := toTopology.nbhd_of s
@[expose] public def nbhd (a: α) : Filter α := toTopology.nbhd a

notation "𝓝[of " x "]" => nbhd_of x
notation "𝓝[" x "]" => nbhd x

public theorem nbhd_of_proper (s: Set α) : Filter.IsProper 𝓝[of s] := Topology.nbhd_of_proper _ _
public theorem nbhd_proper (a: α) : Filter.IsProper 𝓝[a] := Topology.nbhd_proper _ _

public theorem principal_le_nbhd_of (s: Set α) : Filter.principal s ≤ 𝓝[of s] := by
  apply Filter.of_generate
  intro x hx; rw [Set.coe_mem, Filter.mem_principal]
  exact hx.right

/-- Is every point topologically distinguishable? -/
public class IsNeighborHoodInjective (α: Type*) [TopologicalSpace α] where
  nbhd_inj : Function.Injective (𝓝[·]: α -> _)

export IsNeighborHoodInjective (nbhd_inj)

public theorem IsNeighborHoodInjective.of [ExcludedMiddleEq α] (h: ∀x y: α, x ≠ y -> ∃s: Set α, IsOpen α s ∧ ¬(x ∈ s ↔ y ∈ s)) : IsNeighborHoodInjective α where
  nbhd_inj := by
    intro a b eq; dsimp at eq
    apply LEM.byContradiction
    intro ne
    have ⟨s, s_open, g⟩ := h a b ne
    apply g; clear g; apply Iff.intro
    · intro mem
      have : s ∈ 𝓝[a] := by
        apply Filter.generate_of
        apply And.intro; assumption
        intro _ rfl; assumption
      rw [eq] at this
      apply (Filter.mem_principal (s := s) (t := {b})).mp
      apply principal_le_nbhd_of
      assumption; rfl
    · intro mem
      have : s ∈ 𝓝[b] := by
        apply Filter.generate_of
        apply And.intro; assumption
        intro _ rfl; assumption
      rw [←eq] at this
      apply (Filter.mem_principal (s := s) (t := {a})).mp
      apply principal_le_nbhd_of
      assumption; rfl

end TopologicalSpace
