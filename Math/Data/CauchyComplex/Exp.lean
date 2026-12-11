module

public import Math.Data.CauchyComplex.Defs

import Math.Data.CauSeq.Exp
import Math.Data.RSqrtD.Char

namespace Math.CauchyComplex

public def exp (c: CauchyComplex) : CauchyComplex := .ofCauchy <| c.toCauchy.exp
