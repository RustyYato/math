module

public import Math.Algebra.Ring.Defs.Basic
public import Math.Algebra.Semiring.Order.Archimedean

import Math.Algebra.Ring.Order.Lemmas
import Math.Algebra.Ring.Defs.Lemmas

namespace Math

variable [RingOps α] [IsRing α] [LE α] [LT α] [IsOrderedSemiring α]
  [IsArchimedean α] [IsZeroLEOne α] [IsZeroNeOne α]

public theorem exists_intCast_ge (a: α) : ∃n: ℤ, a ≤ n := by
  have ⟨n, hn⟩ := exists_natCast_ge a
  exists n; rwa [intCast_ofNat]
