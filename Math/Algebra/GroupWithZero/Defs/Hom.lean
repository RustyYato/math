module

public import Math.Algebra.GroupWithZero.Defs.Basic
public import Math.Algebra.Monoid.Defs.Hom

import Math.Algebra.GroupWithZero.Defs.Lemmas

namespace Math

public theorem of_func_ne_zero
  [Zero α] [Zero β] [Funlike F α β] [IsZeroHom F α β]
  (f: F) (a: α) (h: f a ≠ 0) : a ≠ 0 := by
  intro g; apply h; rw [g, map_zero]

macro_rules
| `(tactic|invert_tactic_trivial_low_priority) => `(tactic|apply of_func_ne_zero _ _ (by assumption))

public theorem func_ne_zero
  [Zero α] [Zero β] [EmbeddingLike F α β] [IsZeroHom F α β] (f: F) (a: α) (h: a ≠ 0) : f a ≠ 0 := by
  intro g; apply h;
  rw [←map_zero f] at g
  exact EmbeddingLike.coeInjective f g

macro_rules
| `(tactic|invert_tactic_trivial_low_priority) => `(tactic|apply func_ne_zero <;> invert_tactic)

variable
  [GroupWithZeroOps α] [GroupWithZeroOps β]
  [IsGroupWithZero α] [IsGroupWithZero β]

section

variable [Funlike F α β] [IsZeroHom F α β] [IsOneHom F α β] [IsMulHom F α β]

public theorem map_inv?' (f: F) (a: α) (h: f a ≠ 0) : (f a)⁻¹? = f (a⁻¹?) := by
  apply inv?_eq_of_mul
  rw [←map_mul, mul_inv?_cancel, map_one]

public theorem map_div?' (f: F) (a b: α) (h: f b ≠ 0) : f a /? (f b) = f (a /? b) := by
  rw [div?_eq_mul_inv?, div?_eq_mul_inv?, map_mul, map_inv?']

public theorem map_powz?' (f: F) (a: α) (n: ℤ) (h: 0 ≤ n ∨ f a ≠ 0) : f a ^? n = f (a ^? n) := by
  cases n
  rw [powz?_ofNat, powz?_ofNat, map_pown]
  rw [powz?_negSucc, powz?_negSucc, map_pown, map_inv?']
  invert_tactic

end

section

variable [EmbeddingLike F α β] [IsZeroHom F α β] [IsOneHom F α β] [IsMulHom F α β]

public theorem map_inv? (f: F) (a: α) (h: a ≠ 0) : f (a⁻¹?) = (f a)⁻¹? := by
  rw [←map_inv?']

public theorem map_div? (f: F) (a b: α) (h: b ≠ 0) : f (a /? b) = f a /? f b := by
  rw [←map_div?']

public theorem map_powz? (f: F) (a: α) (n: ℤ) (h: 0 ≤ n ∨ a ≠ 0) : f (a ^? n) = f a ^? n := by
  rw [←map_powz?']

end
