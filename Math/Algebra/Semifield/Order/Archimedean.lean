module

public import Math.Algebra.Semifield.Defs.Basic
public import Math.Algebra.Semiring.Order.Archimedean

import Math.Algebra.Semifield.Order.Lemmas
import Math.Algebra.Semifield.Defs.Lemmas

namespace Math

variable [SemifieldOps α] [IsSemifield α] [LE α] [LT α] [IsOrderedSemiring α]

public theorem IsArchimedean.of_natCast_ge (h: ∀a: α, ∃n: ℕ, a ≤ n) : IsArchimedean α where
  exists_nsmul_ge a b hb := by
    have ⟨n, hn⟩ := h (a /? b)
    have := mul_le_mul_of_nonneg_right hn b (le_of_lt hb)
    rw [div?_mul_cancel, ←nsmul_eq_natCast_mul] at this
    exists n
