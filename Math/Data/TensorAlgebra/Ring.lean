module

public import Math.Data.TensorAlgebra.Defs
public import Math.Algebra.Ring.Defs.Basic
public import Math.Algebra.RingQuot.Ring
public import Math.Data.FreeAlgebra.Ring

import Math.Algebra.Ring.Defs.OfEquiv

namespace Math.TensorAlgebra

variable (R: Type*) [RingOps R] [IsRing R] [SMul R V] [Add V]

public instance : RingOps (TensorAlgebra R V) where
  neg a := ⟨-a.toQuot⟩
  sub a b := ⟨a.toQuot - b.toQuot⟩
  toZSMul := ⟨fun n a => ⟨n • a.toQuot⟩⟩
  intCast n := ⟨n⟩

public instance : IsRing (TensorAlgebra R V) := OfEquiv.instIsRing (TensorAlgebra.eqv (R := R) (V := V))
