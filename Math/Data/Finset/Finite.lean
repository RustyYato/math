module

public import Math.Data.Finset.Defs
public import Math.Data.Finite.Collect.Defs

namespace Math.Finset

public def all (α: Type*) [Fintype α] : Finset α where
  toMultiset := ⋃₀ i, i
  nodup := collect_embedding (fun i => i) fun ⦃_ _⦄ a => a

public theorem mem_all [Fintype α] {a: α} : a ∈ all α := by
  apply (mem_collect_iff _ _).mpr
  exists a
