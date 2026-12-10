module

public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Semifield.Order.Archimedean
public import Math.Algebra.Ring.Order.Archimedean

import Math.Algebra.Field.Order.Lemmas
import Math.Algebra.Field.Defs.Lemmas

namespace Math

variable [FieldOps α] [IsField α] [LE α] [LT α] [IsOrderedSemiring α]
  [IsZeroLEOne α]

public theorem IsArchimedean.of_intCast_ge (h: ∀a: α, ∃n: ℤ, a ≤ n) : IsArchimedean α :=
  IsArchimedean.of_natCast_ge <| by
    intro a
    have ⟨n, hn⟩ := h a
    exists n.natAbs
    apply le_trans hn
    rw [←intCast_ofNat]
    apply (intCast_le_intCast _ _).mpr
    apply Int.le_natAbs
