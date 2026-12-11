module

public import Math.Data.Finite.Algebra.Defs
public import Math.Algebra.Semiring.Defs.Basic

import Math.Data.Finite.Algebra.Hom
public import Math.Algebra.Semiring.Defs.Hom

namespace Math

public theorem prod_natCast
  {ft: Fintype ι} [SemiringOps α] [IsSemiring α] [IsComm α]
  (f: ι -> ℕ) : ∏i, (f i: α) = ∏i, f i := by
  show ∏i, RingHom.natCast (f i) = _
  rw [←map_prod]; rfl
