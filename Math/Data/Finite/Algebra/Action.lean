module

public import Math.Data.Finite.Algebra.Defs
public import Math.Algebra.Monoid.Action.Defs.Basic

import Math.Data.Equiv.Basic
import Math.Algebra.Monoid.Defs.Lemmas
import Math.Algebra.Monoid.Action.Defs.Hom
import Math.Data.Finite.Algebra.Hom

namespace Math

public theorem smul_sum
  [Fintype ι] [Zero α] [Add α] [SMul R α]
  [IsAddSemigroup α] [IsAddComm α]
  [IsLawfulSMulZero R α] [IsRightDistribSMul R α]
  (f: ι -> α) (r: R) : r • ∑i, f i = ∑i, r • f i := by
  let smul_hom : α →+ α := {
    toFun a := r • a
    map_zero := smul_zero _
    map_add _ _ := smul_add _ _ _
  }
  change smul_hom (∑i, f i) = (∑i, smul_hom (f i))
  rw [map_sum]

public theorem sum_smul
  [Fintype ι] [Zero α] [Add α] [Zero R] [Add R] [SMul R α]
  [IsAddSemigroup R] [IsAddComm R]
  [IsAddSemigroup α] [IsAddComm α]
  [IsLawfulZeroSMul R α] [IsLeftDistribSMul R α]
  (f: ι -> R) (a: α) :  (∑i, f i) • a = ∑i, f i • a := by
  let smul_hom : R →+ α := {
    toFun r := r • a
    map_zero := zero_smul _
    map_add _ _ := add_smul _ _ _
  }
  change smul_hom (∑i, f i) = (∑i, smul_hom (f i))
  rw [map_sum]

public theorem pown_sum
  [Fintype ι] [One α] [Mul α] [Pow α ℕ] [IsMonoid α]
  [IsSemigroup α] [IsComm α]
  (f: ι -> ℕ) (a: α) : a ^ (∑i, f i) = ∏i, a ^ (f i) := by
  rw [prod_eq_sum_add_of_mul]
  let hom : ℕ →+ AddOfMul α := {
    toFun n := AddOfMul.mk (a ^ n)
    map_zero := zero_nsmul _
    map_add _ _ := add_nsmul _ _ _
  }
  show hom _ = ∑i, hom _
  rw [map_sum]

public theorem prod_pown
  [Fintype ι] [One α] [Mul α] [Pow α ℕ] [IsMonoid α]
  [IsSemigroup α] [IsComm α]
  (f: ι -> α) (n: ℕ) : (∏i, f i) ^ n = ∏i, f i ^ n := by
  let hom : α →* α := {
    toFun a := a ^ n
    map_one := one_pown _
    map_mul _ _ := mul_pown _ _ _
  }
  show hom _ = ∏i, hom _
  rw [map_prod]
