module

public import Math.Topology.Defs

namespace Math

namespace Topology

public inductive IsDisconnected (t: Topology α) (s: Set α) : Prop where
| intro (A B: Set α) (open_a: A.preimage Subtype.val ∈ (t.subspace (· ∈ s)).OpenSets) (open_b: B.preimage Subtype.val ∈ (t.subspace (· ∈ s)).OpenSets) (hA: A.Nonempty) (hB: B.Nonempty) (inter: ∀x ∈ s, x ∉ A ∩ B) (union: A ∪ B = s)

@[expose] public def IsConnected (t: Topology α) (s: Set α) : Prop := ¬t.IsDisconnected s

end Topology

public class IsConnectedSpace (α: Type*) [TopologicalSpace α] where
  isConnected : Topology.IsConnected (α := α) TopologicalSpace.toTopology ⊤

namespace TopologicalSpace

variable [TopologicalSpace α]

@[expose] public def IsDisconnectedOn (s: Set α) : Prop := toTopology.IsDisconnected s

@[expose] public def IsConnectedOn (s: Set α) : Prop := toTopology.IsConnected s

end TopologicalSpace
