module

public import Math.Algebra.Field.AlgebraicClosure.Defs

import Math.Data.Poly.Coeff
import Math.Data.Poly.Ring
import Math.Data.Finite.Choice
import Math.Logic.UniqueChoice
import Math.Algebra.Ring.Defs.Hom
import Math.Algebra.Ring.Defs.Lemmas
import Math.Algebra.Field.Set.Lattice

namespace Math

open scoped Poly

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

public instance id (F: Type*) [FieldOps F] [IsField F] : IsAlgebraicFieldExtension F F where
  is_solution_to_some_poly b := by
    exists Poly.X - Poly.C b
    apply And.intro
    · intro h
      have : 1 - 0 = (0: F) := congrArg (· 1) h
      rw [sub_zero] at this
      exact zero_ne_one this.symm
    · rw [map_sub, Poly.eval_X, Poly.eval_C]
      apply sub_self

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
