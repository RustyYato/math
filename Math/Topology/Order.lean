module

public import Math.Topology.Defs
public import Math.Order.Defs

namespace Math

public inductive Topology.OpenRays (α: Type*) [LT α] : Set α -> Prop where
| down (x: α) : OpenRays α (Set.Iio x)
| up (x: α) : OpenRays α (Set.Ioi x)

@[expose] public def Topology.order (α: Type*) [LE α] [LT α] [IsLinearOrder α] : Topology α :=
  generate { Mem := OpenRays α }

public class IsOrderTopology (α: Type*) [TopologicalSpace α] [LE α] [LT α] [IsLinearOrder α] : Prop where
  eq_order_topology: TopologicalSpace.toTopology = Topology.order α

export IsOrderTopology (eq_order_topology)
