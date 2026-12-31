module

public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Field.Extension.Defs
public import Math.Data.Poly.Defs

import Math.Data.Poly.Coeff
import Math.Data.Finite.Choice
import Math.Logic.UniqueChoice

namespace Math

open scoped Poly

public class AlgebraicFieldExtension (A B: Type*) [FieldOps A] [FieldOps B] [IsField A] [IsField B] extends FieldExtension A B where
  is_solution_to_some_poly : ∀b: B, ∃p: A[X], p ≠ 0 ∧ p.eval b = 0

public class AlgebraicallyClosure (P F: Type*)
  [FieldOps P] [FieldOps F] [IsField P] [IsField F]
  [AlgebraicFieldExtension P F] where
  poly_eq_const_if_no_roots (p: P[X]) :
    (∀i, p.eval i ≠ (0: F)) -> p = Poly.C (p 0)

@[expose] section
namespace AlgebraicFieldExtension

public instance id (F: Type*) [FieldOps F] [IsField F] : FieldExtension F F where

@[instance_reducible]
public def comp
  [ExcludedMiddleEq B]
  [FieldOps A] [IsField A]
  [FieldOps B] [IsField B]
  [FieldOps C] [IsField C]
  (f: AlgebraicFieldExtension B C) (g: AlgebraicFieldExtension A B) : AlgebraicFieldExtension A C where
  toFieldExtension := f.toFieldExtension.comp g.toFieldExtension
  is_solution_to_some_poly c := by
    open Classical.UniqueChoice in
    have ⟨p, p_ne_zero, hp⟩ := is_solution_to_some_poly (A := B) c
    have ⟨_⟩ := Finite.exists_fintype p.Coeff
    have ⟨coeffs, hcoeffs⟩ := Finite.choice (ι := p.Coeff) (α := fun _ => A[X]) (P := fun i a => a ≠ 0 ∧ a.eval (p i) = 0) (by
      intro i
      exact is_solution_to_some_poly (A := A) (p i.val))
    sorry
