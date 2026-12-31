module

public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Field.Extension.Defs
public import Math.Data.Poly.Defs

namespace Math

open scoped Poly

public class IsAlgebraicFieldExtension (A B: Type*) [FieldOps A] [FieldOps B] [IsField A] [IsField B] [ext: FieldExtension A B] where
  is_solution_to_some_poly : ∀b: B, ∃p: A[X], p ≠ 0 ∧ p.eval b = 0

public class IsAlgebraicClosure (P F: Type*)
  [FieldOps P] [FieldOps F] [IsField P] [IsField F]
  [FieldExtension P F]
  [IsAlgebraicFieldExtension P F] : Prop where
  poly_eq_const_if_no_roots (p: P[X]) :
    (∀i, p.eval i ≠ (0: F)) -> p = Poly.C (p 0)
