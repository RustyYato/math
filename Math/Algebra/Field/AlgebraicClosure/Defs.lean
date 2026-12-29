module

public import Math.Algebra.Field.Defs.Basic
public import Math.Data.Poly.Defs

namespace Math

open scoped Poly

public class IsAlgebraicallyClosure (P F: Type*)
  [FieldOps P] [FieldOps F] [IsField P] [IsField F]
  [AlgebraMap P F] [SMul P F] [IsAlgebra P F] where
  poly_eq_const_if_no_roots (p: P[X]) :
    (∀i, p.eval i ≠ (0: F)) ->
    p = Poly.C (p 0)
