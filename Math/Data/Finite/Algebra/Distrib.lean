module

public import Math.Data.Finite.Algebra.Defs
public import Math.Algebra.Semiring.Defs.Basic

import Math.Data.Equiv.Basic
import Math.Algebra.Semiring.Defs.Lemmas
import Math.Data.Finite.Algebra.Hom

namespace Math

public theorem mul_sum
  {ι α: Type*} [Fintype ι]
  [Zero α] [Add α] [Mul α]
  [IsLawfulZeroMul α] [IsLeftDistrib α]
  [IsAddSemigroup α] [IsAddComm α]
  (f: ι -> α) (x: α) : x * ∑i, f i = ∑i, x * f i := by
  let hom : α →+ α := {
    toFun a := x * a
    map_zero := mul_zero _
    map_add _ _ := mul_add _ _ _
  }
  show hom _ = ∑i, hom _
  rw [map_sum]

public theorem sum_mul
  {ι α: Type*} [Fintype ι]
  [Zero α] [Add α] [Mul α]
  [IsLawfulZeroMul α] [IsRightDistrib α]
  [IsAddSemigroup α] [IsAddComm α]
  (f: ι -> α) (x: α) : (∑i, f i) * x = ∑i, f i * x := by
  let hom : α →+ α := {
    toFun a := a * x
    map_zero := zero_mul _
    map_add _ _ := add_mul _ _ _
  }
  show hom _ = ∑i, hom _
  rw [map_sum]
