module

public import Math.Data.Real.Defs

import Math.Data.CauSeq.Exp
import Math.Data.RSqrtD.Char
import Math.Algebra.Norm.Lemmas

namespace Math.Real

public def exp (c: ℝ) : ℝ := .ofCauchy <| c.toCauchy.exp
