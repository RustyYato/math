module

public import Math.Data.Complex.Defs

import Math.Data.CauchyComplex.Exp
import Math.Data.CauchyComplex.Equiv
import Math.Algebra.Semiring.Char

namespace Math.Complex

public def exp : ℂ -> ℂ :=
  CauchyComplex.equiv ∘ CauchyComplex.exp ∘ CauchyComplex.equiv.symm
