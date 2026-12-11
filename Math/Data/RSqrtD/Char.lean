module

public import Math.Data.RSqrtD.Semiring
public import Math.Algebra.Monoid.Char

import Math.Algebra.Semiring.Char

namespace Math

variable {α R: Type*} {r: R}

public instance [AddMonoidOps α] [IsAddMonoid α] [HasChar α n] : HasChar (RsqrtD α r) n where
  nsmul_eq_zero_iff_dvd i := by
    apply Iff.trans _ (HasChar.nsmul_eq_zero_iff_dvd (α := α) i)
    apply Iff.intro
    · intro h a
      exact (RsqrtD.mk.inj (h ⟨a, a⟩)).left
    · intro h a; ext <;> apply h
