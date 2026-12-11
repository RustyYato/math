module

public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Semifield.Order.Lemmas
public import Math.Algebra.Ring.Order.Lemmas

import Math.Algebra.Field.Defs.Lemmas

namespace Math

variable [FieldOps α] [IsDivisionRing α] [LE α] [LT α]
  [IsStrictOrderedSemiring α]
  [IsOrderedCancelAddCommMonoid α]
  [IsLinearOrder α] [IsZeroLEOne α]

public theorem neg_half {a: α} (ha: a < 0) : a /? (2: ℕ) < 0 := by
  rw [←neg_lt_neg_iff, neg_zero, ←neg_div?]
  apply pos_div?
  rwa [←neg_lt_neg_iff, neg_zero, neg_neg]
  exact pos_natCast_succ 1
