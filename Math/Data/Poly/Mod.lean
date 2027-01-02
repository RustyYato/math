module

public import Math.Data.Poly.Defs
public import Math.Algebra.Monoid.Units

namespace Math.Poly

variable [SemiringOps P] [IsSemiring P]

public def mod.go (a b: P[X]) (h: ∃i, b.IsDegreeP1 i ∧ IsUnit (b i)) : P[X] :=
    sorry

public def mod (a b: P[X]) (h: ∃i, b.IsDegreeP1 i ∧ IsUnit (b i)) : P[X] :=
    sorry
