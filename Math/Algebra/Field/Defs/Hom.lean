module

public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Ring.Defs.Hom

import Math.Algebra.Ring.Defs.Lemmas

namespace Math

variable
  [FieldOps A] [IsDivisionRing A]
  [RingOps B] [IsRing B] [IsZeroNeOne B]
  [Funlike F A B]
  [IsZeroHom F A B] [IsOneHom F A B]
  [IsAddHom F A B] [IsMulHom F A B]
  [ExcludedMiddleEq A]

public theorem field_hom_inj (f: F) : Function.Injective f := by
  intro a b h
  replace h : f (a - b) = 0 := by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  apply LEM.byContradiction
  intro g
  have := congrArg (fun x => x * f (a - b)⁻¹?) h
  rw [zero_mul, ←map_mul, mul_inv?_cancel, map_one] at this
  exact zero_ne_one this.symm

public instance : EmbeddingLike F A B where
  coeInjective := field_hom_inj
