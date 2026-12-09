module

public import Math.Data.RSqrtD.Semiring
public import Math.Algebra.Ring.Defs.Basic
public import Math.Algebra.Group.Defs.Prod
public import Math.Algebra.Group.Defs.OfEquiv

import Math.Algebra.Ring.Defs.Lemmas

import Math.Algebra.Group.Defs.Lemmas

namespace Math.RsqrtD

variable {α R: Type*} {r: R}

public instance [AddGroupOps α] [IsAddGroup α] : IsAddGroup (RsqrtD α r) where
  sub_eq_add_neg a b := by ext <;> apply sub_eq_add_neg
  ofNat_zsmul a b := by ext <;> apply ofNat_zsmul
  negSucc_zsmul a b := by ext <;> apply negSucc_zsmul
  neg_add_cancel a := by ext <;> apply neg_add_cancel

public instance [Zero α] [Neg α] [NatCast α] [IntCast α] [IsLawfulIntCast α] [IsLawfulNegZero α]  : IsLawfulIntCast (RsqrtD α r) where
  intCast_ofNat n := by
    ext <;> dsimp
    rw [intCast_ofNat]
  intCast_negSucc n := by
    ext <;> dsimp
    rw [intCast_negSucc]; rw [neg_zero]

public instance [AddGroupOps α]
  [NatCast α] [IntCast α] [One α]
  [IsAddGroupWithOne α] : IsAddGroupWithOne (RsqrtD α r) where

variable [RingOps α] [IsRing α]
  [SemiringOps R] [IsSemiring R]
  [SMul R α] [AlgebraMap R α] [IsAlgebra R α]

public instance : IsRing (RsqrtD α r) where

@[expose] public def conj : RsqrtD α r →+* RsqrtD α r where
  toFun a := { real := a.real, imag := -a.imag }
  map_zero := by ext <;> dsimp; rw [neg_zero]
  map_one := by ext <;> dsimp; rw [neg_zero]
  map_add a b := by ext; dsimp; dsimp; rw [neg_add_neg]
  map_mul a b := by
    ext <;> dsimp
    · rw [←smul_mul, ←smul_mul, ←neg_mul_left, ←neg_mul_right, neg_neg]
    · rw [←neg_add_neg, ←neg_mul_left, ←neg_mul_right]

@[simp] public theorem conj_real (a: RsqrtD α r) : (conj a).real = a.real := rfl
@[simp] public theorem conj_imag (a: RsqrtD α r) : (conj a).imag = -a.imag := rfl

@[expose] public def conjEquiv : RsqrtD α r ≃+* RsqrtD α r where
  toRingHom := conj
  invFun := conj
  leftInv a := by ext; rfl; apply neg_neg
  rightInv a := by ext; rfl; apply neg_neg

@[simp] public theorem conjEquiv_symm (a: RsqrtD α r) : conjEquiv.symm a = conjEquiv a := rfl
@[simp] public theorem conjEquiv_real (a: RsqrtD α r) : (conjEquiv a).real = a.real := rfl
@[simp] public theorem conjEquiv_imag (a: RsqrtD α r) : (conjEquiv a).imag = -a.imag := rfl
