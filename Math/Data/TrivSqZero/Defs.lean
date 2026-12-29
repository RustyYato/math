module

public import Math.Algebra.Monoid.Action.Defs.Basic
public import Math.Algebra.Module.Defs.Basic

namespace Math

@[ext] public structure TrivialSquareZero (R M: Type*) where
  scalar: R
  value: M

namespace TrivialSquareZero

@[expose] public def inl [Zero M] (r: R) : TrivialSquareZero R M where
  scalar := r
  value := 0

@[expose] public def inr [Zero R] (m: M) : TrivialSquareZero R M where
  scalar := 0
  value := m

public instance [Zero R] [Zero M] : Zero (TrivialSquareZero R M) where
  zero := inr 0

public instance [Add R] [Add M] : Add (TrivialSquareZero R M) where
  add a b := {
    scalar := a.scalar + b.scalar
    value := a.value + b.value
  }

public instance [SMul S R] [SMul S M] : SMul S (TrivialSquareZero R M) where
  smul s a := {
    scalar := s • a.scalar
    value := s • a.value
  }

public theorem inl_add_inr
  [Zero R] [Zero M] [Add R] [Add M] [IsLawfulZero R] [IsLawfulZero M]
  (r: R) (m: M): inl r + inr m = TrivialSquareZero.mk r m := by
  ext; apply add_zero; apply zero_add

@[elab_as_elim, cases_eliminator]
public theorem cases
  [Zero R] [Zero M] [Add R] [Add M] [IsLawfulZero R] [IsLawfulZero M]
  {motive: TrivialSquareZero R M -> Prop}
  (add: ∀(r: R) (m: M), motive (inl r + inr m))
  (val: TrivialSquareZero R M): motive val := by
  cases val
  rw [←inl_add_inr]
  apply add

public instance [AddMonoidOps R] [AddMonoidOps M] : AddMonoidOps (TrivialSquareZero R M) := inferInstance

public instance
  [AddMonoidOps R] [AddMonoidOps M]
  [IsAddMonoid R] [IsAddMonoid M]
  : IsAddMonoid (TrivialSquareZero R M) where
  add_assoc _ _ _ := by ext <;> apply add_assoc
  add_zero _ := by ext <;> apply add_zero
  zero_add _ := by ext <;> apply zero_add
  zero_nsmul _ := by ext <;> apply zero_nsmul
  succ_nsmul _ _ := by ext <;> apply succ_nsmul
public instance
  [Add R] [Add M] [IsAddComm R] [IsAddComm M]
  : IsAddComm (TrivialSquareZero R M) where
  add_comm _ _ := by ext <;> apply add_comm

public instance [Zero M] [One R] : One (TrivialSquareZero R M) where
  one := inl 1

public instance [Zero M] [NatCast R] : NatCast (TrivialSquareZero R M) where
  natCast n := inl n

public instance [Zero M] [IntCast R] : IntCast (TrivialSquareZero R M) where
  intCast n := inl n

@[simp] public theorem zero_scalar [Zero R] [Zero M] : scalar (R := R) (M := M) 0 = 0 := rfl
@[simp] public theorem zero_value [Zero R] [Zero M] : value (R := R) (M := M) 0 = 0 := rfl

@[simp] public theorem add_scalar [Add R] [Add M] (a b: TrivialSquareZero R M) : (a + b).scalar = a.scalar + b.scalar := rfl
@[simp] public theorem add_value [Add R] [Add M] (a b: TrivialSquareZero R M) : (a + b).value = a.value + b.value := rfl

@[simp] public theorem one_scalar [One R] [Zero M] : scalar (R := R) (M := M) 1 = 1 := rfl
@[simp] public theorem one_value [One R] [Zero M] : value (R := R) (M := M) 1 = 0 := rfl

public instance
  [Mul R] [Add M] [SMul R M] [SMul Rᵐᵒᵖ M]
 : Mul (TrivialSquareZero R M) where
-- (a + b i) * (c * d i)
-- a * c + a * d i + b i * c + b i * d i
-- a * c + a •> d i + b i <• c
  mul a b := {
    scalar := a.scalar * b.scalar
    value := a.scalar •> b.value + a.value <• b.scalar
  }

@[simp] public theorem mul_scalar [Mul R] [Add M] [SMul R M] [SMul Rᵐᵒᵖ M] (a b: TrivialSquareZero R M) : (a * b).scalar = a.scalar * b.scalar := rfl
@[simp] public theorem mul_value [Mul R] [Add M] [SMul R M] [SMul Rᵐᵒᵖ M] (a b: TrivialSquareZero R M) : (a * b).value = a.scalar •> b.value + a.value <• b.scalar := rfl

public instance [One R] [Mul R] [Zero M] [Add M] [SMul R M] [SMul Rᵐᵒᵖ M]
  [IsLawfulOne R] [IsLawfulZero M]
  [IsLawfulSMulZero R M] [IsLawfulSMulZero Rᵐᵒᵖ M]
  [IsLawfulOneSMul R M] [IsLawfulOneSMul Rᵐᵒᵖ M]
  : IsLawfulOne (TrivialSquareZero R M) where
  mul_one a := by
    ext <;> dsimp [rsmul, lsmul]
    apply mul_one; rw [smul_zero, zero_add]
    apply one_smul (R := Rᵐᵒᵖ) (α := M)
  one_mul a := by
    ext <;> dsimp [rsmul, lsmul]
    apply one_mul; rw [smul_zero, add_zero]
    apply one_smul (R := R) (α := M)

public instance [Mul R] [Add M] [SMul R M] [SMul Rᵐᵒᵖ M]
  [IsSemigroup R] [IsLawfulMulSMul R M] [IsLawfulMulSMul Rᵐᵒᵖ M]
  [IsRightDistribSMul R M] [IsRightDistribSMul Rᵐᵒᵖ M]
  [IsSMulComm Rᵐᵒᵖ R M] [IsAddSemigroup M]
  : IsSemigroup (TrivialSquareZero R M) where
  mul_assoc a b c := by
    ext <;> dsimp
    rw [mul_assoc]
    rw [mul_lsmul, mul_rsmul, add_rsmul, lsmul_add,
      add_assoc]; congr 2
    unfold lsmul rsmul
    apply smul_comm

section

variable [One R] [Mul R] [Zero M] [Add M] [SMul R M] [SMul Rᵐᵒᵖ M]
  [IsSemigroup R] [IsLawfulMulSMul R M] [IsLawfulMulSMul Rᵐᵒᵖ M]
  [IsRightDistribSMul R M] [IsRightDistribSMul Rᵐᵒᵖ M]
  [IsSMulComm Rᵐᵒᵖ R M] [IsAddSemigroup M]
  [IsLawfulOne R] [IsLawfulZero M]
  [IsLawfulSMulZero R M] [IsLawfulSMulZero Rᵐᵒᵖ M]
  [IsLawfulOneSMul R M] [IsLawfulOneSMul Rᵐᵒᵖ M]

public instance : Pow (TrivialSquareZero R M) ℕ := DefaultPowN.instPowNat
public instance : IsLawfulPowN (TrivialSquareZero R M) := DefaultPowN.instIsLawfulPowN
public instance : IsMonoid (TrivialSquareZero R M) where

variable [Zero R] [IsLawfulZeroMul R] [IsLawfulZeroSMul R M] [IsLawfulZeroSMul Rᵐᵒᵖ M]

public instance : IsLawfulZeroMul (TrivialSquareZero R M) where
  mul_zero a := by
    ext <;> dsimp [lsmul, rsmul]
    apply mul_zero
    rw [smul_zero, zero_add]
    apply zero_smul (R := Rᵐᵒᵖ) (α := M)
  zero_mul a := by
    ext <;> dsimp [lsmul, rsmul]
    apply zero_mul
    rw [smul_zero, add_zero]
    apply zero_smul (R := R) (α := M)

variable [Add R] [IsLeftDistribSMul R M] [IsLeftDistribSMul Rᵐᵒᵖ M]

public instance [NatCast R] [IsLawfulNatCast R] : IsLawfulNatCast (TrivialSquareZero R M) where
  natCast_zero := by ext; apply natCast_zero; rfl
  natCast_succ n := by ext; apply natCast_succ; symm; apply add_zero

public instance [IsLeftDistrib R] [IsAddComm M] : IsLeftDistrib (TrivialSquareZero R M) where
  mul_add k a b := by
    ext <;> dsimp [lsmul, rsmul]
    rw [mul_add]
    rw [smul_add, add_assoc, add_assoc]
    congr 1
    change _ + (MulOpp.mk a.scalar + MulOpp.mk b.scalar) • _ = _
    rw [add_smul, add_left_comm]
public instance [IsRightDistrib R] [IsAddComm M] : IsRightDistrib (TrivialSquareZero R M) where
  add_mul k a b := by
    ext <;> dsimp [lsmul, rsmul]
    rw [add_mul]
    rw [smul_add, add_smul, add_assoc, add_assoc]
    congr 1
    rw [add_left_comm]
public instance [SMul ℕ R] [SMul ℕ M] [IsNonUnitalNonAssocSemiring R] [IsAddMonoid M] [IsAddComm R] [IsAddComm M] : IsNonUnitalNonAssocSemiring (TrivialSquareZero R M) where

end

public instance
  [SemiringOps R] [IsSemiring R]
  [AddMonoidOps M] [IsAddMonoid M] [IsAddComm M]
  [SMul R M] [SMul Rᵐᵒᵖ M]
  [IsModule R M] [IsModule Rᵐᵒᵖ M]
  [IsSMulComm Rᵐᵒᵖ R M]
  : IsSemiring (TrivialSquareZero R M) where
