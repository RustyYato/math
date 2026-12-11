module

public import Math.Data.Finite.Algebra.Defs
public import Math.Algebra.GroupWithZero.Defs.Basic

import Math.Algebra.GroupWithZero.Defs.Lemmas

namespace Math

variable
  [GroupWithZeroOps α] [IsGroupWithZero α]
  [IsComm α] [NoZeroDivisors α]

public theorem prod_inv?
  {ft: Fintype ι}
  (f: ι -> α) (hf: ∀i, f i ≠ 0) :
  ∏i, (f i)⁻¹?~(hf i) = (∏i, f i)⁻¹?~(by
    intro h; have ⟨i, hi⟩ := of_prod_eq_zero h
    exact hf i hi) := by
  apply eq_inv?_of_mul
  rw [prod_pairwise]
  conv => { arg 1; arg 1; intro i; rw [inv?_mul_cancel] }
  rw [prod_const, one_pown]

public theorem prod_div?
  {ft: Fintype ι}
  (f g: ι -> α) (hg: ∀i, g i ≠ 0) :
  ∏i, f i /? (g i)~(hg i) = (∏i, f i) /? (∏i, g i)~(by
    intro h; have ⟨i, hi⟩ := of_prod_eq_zero h
    exact hg i hi) := by
  simp [div?_eq_mul_inv?]
  rw [←prod_pairwise, prod_inv?]
