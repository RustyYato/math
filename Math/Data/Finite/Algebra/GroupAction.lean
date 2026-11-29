module

public import Math.Data.Finite.Algebra.Defs
public import Math.Algebra.Group.Defs.Basic

import Math.Data.Equiv.Basic
import Math.Algebra.Group.Defs.Lemmas
import Math.Data.Finite.Algebra.Hom

namespace Math

public theorem powz_sum
  [Fintype ι] [GroupOps α] [IsGroup α] [IsComm α]
  (f: ι -> ℤ) (a: α) : a ^ (∑i, f i) = ∏i, a ^ (f i) := by
  rw [prod_eq_sum_add_of_mul]
  let hom : ℤ →+ AddOfMul α := {
    toFun n := AddOfMul.mk (a ^ n)
    map_zero := zero_zsmul _
    map_add _ _ := add_zsmul _ _ _
  }
  show hom _ = ∑i, hom _
  rw [map_sum]

public theorem prod_powz
  [Fintype ι] [GroupOps α] [IsGroup α] [IsComm α]
  (f: ι -> α) (n: ℤ) : (∏i, f i) ^ n = ∏i, f i ^ n := by
  let hom : α →* α := {
    toFun a := a ^ n
    map_one := one_powz _
    map_mul _ _ := mul_powz _ _ _
  }
  show hom _ = ∏i, hom _
  rw [map_prod]
