module

public import Math.Algebra.GroupWithZero.Defs.Basic
public import Math.Algebra.Monoid.Defs.OfEquiv

import Math.Algebra.GroupWithZero.Defs.Lemmas

namespace Math.OfEquiv

variable (f: α ≃ β)

theorem f_symm_ne_zero [Zero α] (a: OfEquiv f) (ha: a ≠ 0) : f.symm a ≠ 0 := by
  intro h; apply ha; rw [←f.symm_apply a, h]; rfl

@[simp] def eqv : α ≃ OfEquiv f := f

macro_rules
| `(tactic|invert_tactic_trivial_low_priority) => `(tactic|apply f_symm_ne_zero <;> invert_tactic)

public instance [Zero α] [CheckedInv? α] : CheckedInv? (OfEquiv f) where
  checked_inv a h := f (f.symm a)⁻¹?
public instance [Zero α] [CheckedDiv? α] : CheckedDiv? (OfEquiv f) where
  checked_div a b h := f ((f.symm a) /? (f.symm b))
public instance [Zero α] [CheckedZPow? α] : CheckedZPow? (OfEquiv f) where
  checked_pow a n h := f ((f.symm a) ^? n)

@[simp] public theorem of_mk_ne_zero [Zero α] (a: α) (ha: mk (f := f) a ≠ 0) : a ≠ 0 := by
  intro h; apply ha; rw [h]; rfl

macro_rules
| `(tactic|invert_tactic_trivial_low_priority) => `(tactic|apply of_mk_ne_zero <;> assumption)

@[simp] public theorem mk_inv? [Zero α] [CheckedInv? α] (a: α) (ha: mk a ≠ 0) : (mk (f := f) a)⁻¹? = mk (f := f) (a⁻¹?) := by
  unfold mk
  show f (f.symm (f a))⁻¹?~(_) = _
  simp; rfl
@[simp] public theorem mk_div? [Zero α] [CheckedDiv? α] (a b: α) (ha: mk b ≠ 0) : (mk (f := f) a) /? (mk (f := f) b) = mk (f := f) (a /? b) := by
  unfold mk
  show f (f.symm (f a) /? (f.symm (f b))~(_)) = _
  simp; rfl
@[simp] public theorem mk_powz? [Zero α] [CheckedZPow? α] (a: α) (n: ℤ) (ha: 0 ≤ n ∨ mk (f := f) a ≠ 0) : (mk (f := f) a) ^? n = mk (f := f) (a ^? n) := by
  unfold mk
  show f (f.symm (f a) ^? n~(_)) = _
  simp; rfl

public instance [Zero α] [One α] [IsZeroNeOne α] : IsZeroNeOne (OfEquiv f) where
  zero_ne_one h := zero_ne_one (f.inj h)
public instance [Zero α] [Mul α] [NoZeroDivisors α] : NoZeroDivisors (OfEquiv f) where
  of_mul_eq_zero {a b} h := by
    have := of_mul_eq_zero (a := a.get) (b := b.get) (by
      induction a with | mk a =>
      induction b with | mk b =>
      simp
      simp at h
      exact mk.inj h)
    rcases this with h | h
    left; induction a; simp at h; rw [h]; rfl
    right; induction b; simp at h; rw [h]; rfl

public instance [Zero α] [One α] [CheckedInv? α] [Mul α] [IsLawfulInv?Left α] : IsLawfulInv?Left (OfEquiv f) where
  inv?_mul_cancel a h := by
    induction a with | mk a =>
    simp [inv?_mul_cancel]
public instance [Zero α] [One α] [CheckedInv? α] [Mul α] [IsLawfulInv?Right α] : IsLawfulInv?Right (OfEquiv f) where
  mul_inv?_cancel a h := by
    induction a with | mk a =>
    simp [mul_inv?_cancel]
public instance [Zero α] [CheckedInv? α] [CheckedDiv? α] [Mul α] [IsLawfulDiv? α] : IsLawfulDiv? (OfEquiv f) where
  div?_eq_mul_inv? a b h := by
    induction a with | mk a =>
    induction b with | mk b =>
    simp [div?_eq_mul_inv?]
public instance [Zero α] [CheckedInv? α] [CheckedZPow? α] [Mul α] [Pow α ℕ] [IsLawfulPowZ? α] : IsLawfulPowZ? (OfEquiv f) where
  powz?_ofNat a n := by
    induction a with | _ =>
    simp [powz?_ofNat]
  powz?_negSucc a n h := by
    induction a with | _ =>
    simp; rw [powz?_negSucc]
public instance [GroupWithZeroOps α] : GroupWithZeroOps (OfEquiv f) where
public instance [GroupWithZeroOps α] [IsGroupWithZero α] : IsGroupWithZero (OfEquiv f) where
