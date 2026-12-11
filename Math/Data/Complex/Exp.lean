module

public import Math.Data.Complex.Defs

import Math.Data.CauchyComplex.Exp
import Math.Data.CauchyComplex.Equiv
import Math.Algebra.Semiring.Char

namespace Math.Complex

public def exp : ℂ -> ℂ :=
  CauchyComplex.equiv ∘ CauchyComplex.exp ∘ CauchyComplex.equiv.symm

instance : OfScientific ℚ where
  ofScientific n b m :=
      (n * ((10: ℕ): ℚ) ^? (bif b then -m else m): ℚ)

instance : OfScientific ℝ where
  ofScientific n b m := Real.ratCast (OfScientific.ofScientific n b m)
