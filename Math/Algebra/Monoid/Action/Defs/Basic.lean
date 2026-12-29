module

public import Math.Algebra.Monoid.Defs.Basic
import Math.Algebra.Monoid.Defs.Lemmas

namespace Math

section Property

public class IsLawfulOneSMul (R α: Type*) [One R] [SMul R α] where
  one_smul (a: α) : (1: R) • a = a

public class IsLawfulSMulZero (R α: Type*) [Zero α] [SMul R α] where
  smul_zero (r: R) : r • (0: α) = 0

public class IsLawfulZeroSMul (R α: Type*) [Zero R] [Zero α] [SMul R α] where
  zero_smul (a: α) : (0: R) • a = 0

public class IsLawfulMulSMul (R α: Type*) [Mul R] [SMul R α] where
  mul_smul (r s: R) (a: α) : (r * s) • a = r • s • a

public class IsLeftDistribSMul (R α: Type*) [Add R] [Add α] [SMul R α] where
  add_smul (r s: R) (a: α) : (r + s) • a = r • a + s • a

public class IsRightDistribSMul (R α: Type*) [Add α] [SMul R α] where
  smul_add (r: R) (a b: α) : r • (a + b) = r • a + r • b

public class IsSMulComm (R S α: Type*) [SMul R α] [SMul S α] where
  smul_comm (r: R) (s: S) (a: α) : r • s • a = s • r • a

public class IsScalarTower (R S α: Type*) [SMul R α] [SMul S α] [SMul R S] where
  smul_assoc (r: R) (s: S) (a: α) : (r • s) • a = r • s • a

public class IsCentralScalar (R α : Type*) [SMul R α] [SMul Rᵐᵒᵖ α]: Prop where
  rsmul_eq_lsmul : ∀(r : R) (a : α), a <• r = r •> a

export IsLawfulOneSMul (one_smul)
export IsLawfulSMulZero (smul_zero)
export IsLawfulZeroSMul (zero_smul)
export IsLawfulMulSMul (mul_smul)
export IsLeftDistribSMul (add_smul)
export IsRightDistribSMul (smul_add)
export IsSMulComm (smul_comm)
export IsScalarTower (smul_assoc)
export IsCentralScalar (rsmul_eq_lsmul)

public instance [Mul R] [IsComm R] [SMul R α]
  [IsLawfulMulSMul R α] : IsSMulComm R R α where
  smul_comm r s a := by rw [←mul_smul, ←mul_smul, mul_comm]

public instance [Mul R] [SMul R α] [IsLawfulMulSMul R α] : IsScalarTower R R α where
  smul_assoc r s a := by rw [←mul_smul]; rfl

end Property

section Basic

public instance [AddMonoidOps α] [IsAddMonoid α] [IsAddComm α] : IsRightDistribSMul ℕ α where
  smul_add r a b := nsmul_add a b r
public instance [AddMonoidOps α] [IsAddMonoid α] : IsLeftDistribSMul ℕ α where
  add_smul r s a := add_nsmul a r s
public instance [AddMonoidOps α] [IsAddMonoid α] : IsLawfulZeroSMul ℕ α where
  zero_smul := zero_nsmul
public instance [AddMonoidOps α] [IsAddMonoid α] : IsLawfulSMulZero ℕ α where
  smul_zero := nsmul_zero
public instance [AddMonoidOps α] [IsAddMonoid α] : IsLawfulOneSMul ℕ α where
  one_smul := one_nsmul
public instance [AddMonoidOps α] [IsAddMonoid α] : IsLawfulMulSMul ℕ α where
  mul_smul r s a := mul_nsmul a r s
public instance
  [AddMonoidOps α] [IsAddMonoid α]
  [SMul R α] [IsLawfulSMulZero R α] [IsRightDistribSMul R α]
  : IsSMulComm ℕ R α where
  smul_comm r s a := by
    induction r with
    | zero => rw [zero_smul, zero_smul, smul_zero]
    | succ n ih => rw [succ_nsmul, succ_nsmul, smul_add, ih]
public instance
  [AddMonoidOps R] [IsAddMonoid R]
  [AddMonoidOps α] [IsAddMonoid α]
  [SMul R α] [IsLawfulZeroSMul R α] [IsLeftDistribSMul R α]
  : IsScalarTower ℕ R α where
  smul_assoc r s a := by
    induction r with
    | zero => rw [zero_nsmul, zero_nsmul, zero_smul]
    | succ n ih => rw [succ_nsmul, succ_nsmul, add_smul, ih]
public instance [AddMonoidOps α] [IsAddMonoid α] : IsScalarTower ℕ ℕ α := inferInstance

public instance [Zero α] [Mul α] [IsLawfulZeroMul α] : IsLawfulSMulZero α α where
  smul_zero := mul_zero
public instance [Zero α] [Mul α] [IsLawfulZeroMul α] : IsLawfulZeroSMul α α where
  zero_smul := zero_mul
public instance [Mul α] [IsSemigroup α] : IsLawfulMulSMul α α where
  mul_smul := mul_assoc
public instance [One α] [Mul α] [IsLawfulOne α] : IsLawfulOneSMul α α where
  one_smul := one_mul

public instance [Mul R] : SMul Rᵐᵒᵖ R where
  smul a b := b * a.get

public instance [Zero R] [Mul R] [IsLawfulZeroMul R] : IsLawfulSMulZero Rᵐᵒᵖ R where
  smul_zero := zero_mul (α := R)
public instance [Zero R] [Mul R] [IsLawfulZeroMul R] : IsLawfulZeroSMul Rᵐᵒᵖ R where
  zero_smul := mul_zero (α := R)
public instance [One R] [Mul R] [IsLawfulOne R] : IsLawfulOneSMul Rᵐᵒᵖ R where
  one_smul := mul_one (α := R)
public instance [Mul R] [IsSemigroup R] : IsScalarTower Rᵐᵒᵖ Rᵐᵒᵖ R where
  smul_assoc := mul_assoc (α := Rᵐᵒᵖ)
public instance [Mul R] [IsSemigroup R] [IsComm R] : IsScalarTower Rᵐᵒᵖ R R where
  smul_assoc _ _ _ := mul_right_comm (α := R) _ _ _
public instance [Mul R] [IsSemigroup R] [IsComm R] : IsScalarTower R Rᵐᵒᵖ R where
  smul_assoc _ _ _ := mul_left_comm (α := R) _ _ _
public instance [Mul R] [IsSemigroup R] : IsSMulComm R Rᵐᵒᵖ R where
  smul_comm a b c := by
    change a * (c * b.get) = a * c * b.get
    rw [mul_assoc]
public instance [Mul R] [IsSemigroup R] : IsSMulComm Rᵐᵒᵖ R R where
  smul_comm _ _ _ := mul_assoc (α := R) _ _ _
public instance [Mul R] [IsSemigroup R] : IsLawfulMulSMul Rᵐᵒᵖ R where
  mul_smul _ _ _ := (mul_assoc (α := R) _ _ _).symm

end Basic

public theorem mul_lsmul [Mul R] [SMul R A] [IsLawfulMulSMul R A] (r s: R) (a: A) : (r * s) •> a = r •> s •> a := mul_smul _ _ _
public theorem mul_rsmul [Mul R] [SMul Rᵐᵒᵖ A] [IsLawfulMulSMul Rᵐᵒᵖ A] (r s: R) (a: A) : a <• (r * s) = a <• r <• s := mul_smul (R := Rᵐᵒᵖ) (α := A) _ _ _

public theorem lsmul_add [Mul R] [Add A] [SMul R A] [IsRightDistribSMul R A] (r: R) (a b: A) : r •> (a + b) = r •> a + r •> b := smul_add _ _ _
public theorem add_rsmul [Mul R] [Add A] [SMul Rᵐᵒᵖ A] [IsRightDistribSMul Rᵐᵒᵖ A] (r: R) (a b: A) : (a + b) <• r = a <• r + b <• r := smul_add (R := Rᵐᵒᵖ) (α := A) _ _ _
