module

public import Math.Algebra.Module.Defs.Basic
public import Math.Algebra.Semiring.Defs.Lemmas

namespace Math

public instance [SemiringOps R] [IsSemiring R] : IsModule Rᵐᵒᵖ R where
