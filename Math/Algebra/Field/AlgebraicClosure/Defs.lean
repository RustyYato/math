module

public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Field.Extension.Defs
public import Math.Data.Poly.Defs

import Math.Data.Poly.Coeff
import Math.Data.Finite.Choice
import Math.Logic.UniqueChoice
import Math.Algebra.Field.Set.Lattice

namespace Math

open scoped Poly

public class IsAlgebraicFieldExtension (A B: Type*) [FieldOps A] [FieldOps B] [IsField A] [IsField B] [ext: FieldExtension A B] where
  is_solution_to_some_poly : ∀b: B, ∃p: A[X], p ≠ 0 ∧ p.eval b = 0

public class AlgebraicallyClosure (P F: Type*)
  [FieldOps P] [FieldOps F] [IsField P] [IsField F]
  [FieldExtension P F]
  [IsAlgebraicFieldExtension P F] where
  poly_eq_const_if_no_roots (p: P[X]) :
    (∀i, p.eval i ≠ (0: F)) -> p = Poly.C (p 0)

@[expose] section
namespace IsAlgebraicFieldExtension

instance
  [FieldOps A] [IsField A]
  [FieldOps B] [IsField B]
  [SMul A B] [AlgebraMap A B] [IsAlgebra A B]
  (s: Set B)
  : FieldExtension A (Subfield.closure (s ∪ Set.range (algebraMap A): Set B)) where
  smul := _
  toRingHom := {
    toFun a := {
      val := algebraMap A a
      property := by
        apply Subfield.sub_closure
        right; apply Set.mem_range'
    }
    map_zero := by ext; apply map_zero
    map_one := by ext; apply map_one
    map_add _ _ := by ext; apply map_add
    map_mul _ _ := by ext; apply map_mul
  }
  smul_def _ _ := rfl
  commutes _ _ := mul_comm _ _

instance [FieldOps A] [IsField A] [FieldOps B] [IsField B]
  [FieldExtension A B]
  (s: Subfield A)
  : FieldExtension s B where
  smul := _
  commutes _ _ := mul_comm _ _
  smul_def _ _ := rfl
  toRingHom :=
    (algebraMap A).comp <| {
      toFun := Subtype.val
      map_zero := rfl
      map_one := rfl
      map_add _ _ := rfl
      map_mul _ _ := rfl
    }

public instance id (F: Type*) [FieldOps F] [IsField F] : FieldExtension F F where

public theorem comp
  [ExcludedMiddleEq B]
  [FieldOps A] [IsField A]
  [FieldOps B] [IsField B]
  [FieldOps C] [IsField C]
  (f: FieldExtension B C) (g: FieldExtension A B)
  [IsAlgebraicFieldExtension A B]
  [IsAlgebraicFieldExtension B C]
  : IsAlgebraicFieldExtension A C (ext := f.comp g) :=
  let _ := f.comp g
  {
  is_solution_to_some_poly x := by
    open Classical.UniqueChoice in
    have ⟨p, p_ne_zero, hp⟩ := is_solution_to_some_poly (A := B) x
    have ⟨_⟩ := Finite.exists_fintype p.Coeff
     -- the field extension of A by the coefficients of p
    let L := Subfield.closure ((Set.range p) ∪ Set.range (algebraMap A))
    have : ∃p: L[X], p.eval x = 0 := by sorry
    -- the field extension of L by x
    -- in particular this is guaranteed
    -- to be algebraic by construction
    let Lx := Subfield.closure (insert x <| Set.range (algebraMap L))
    -- now, `Lx` is also a finite extension over the ground field `A`
    -- which means that it is an algebraic extension over `A`
    -- and since it contains `x`, that means that `x` is algebraic
    sorry
  }
