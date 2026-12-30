module

public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Field.Extension.Defs
public import Math.Data.Poly.Defs

namespace Math

open scoped Poly

public class AlgebraicFieldExtension (A B: Type*) [FieldOps A] [FieldOps B] [IsField A] [IsField B] extends FieldExtension A B where
  is_solution_to_some_poly : ∀b: B, ∃p: A[X], p.eval b = 0

public class AlgebraicallyClosure (P F: Type*)
  [FieldOps P] [FieldOps F] [IsField P] [IsField F]
  [AlgebraicFieldExtension P F] where
  poly_eq_const_if_no_roots (p: P[X]) :
    (∀i, p.eval i ≠ (0: F)) -> p = Poly.C (p 0)
