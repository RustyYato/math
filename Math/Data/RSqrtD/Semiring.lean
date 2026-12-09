module

public import Math.Data.RSqrtD.Defs
public import Math.Algebra.Monoid.Defs.Prod
public import Math.Algebra.Monoid.Defs.OfEquiv
public import Math.Algebra.Algebra.Defs.Basic
public import Math.Algebra.Monoid.Action.Defs.Basic

namespace Math.RsqrtD

variable {α R: Type*} {r: R}

@[expose] public def add_eqv_prod : (α × α) ≃ RsqrtD α r where
  toFun a := ⟨a.1, a.2⟩
  invFun a := ⟨a.1, a.2⟩
  leftInv _ := rfl
  rightInv _ := rfl

public instance [AddMonoidOps α] [IsAddMonoid α] : IsAddMonoid (RsqrtD α r) where
  add_assoc _ _ _ := by ext <;> apply add_assoc
  zero_add _ := by ext <;> apply zero_add
  add_zero _ := by ext <;> apply add_zero
  zero_nsmul _ := by ext <;> apply zero_nsmul
  succ_nsmul _ _ := by ext <;> apply succ_nsmul

public instance [Add α] [IsAddComm α] : IsAddComm (RsqrtD α r) where
  add_comm a b := by ext <;> apply add_comm

public instance [Zero α] [One α] [Add α] [NatCast α] [IsLawfulNatCast α] [IsLawfulZero α]  : IsLawfulNatCast (RsqrtD α r) where
  natCast_zero := by
    ext <;> dsimp
    rw [natCast_zero]
  natCast_succ n := by
    ext <;> dsimp
    rw [natCast_succ]
    rw [add_zero]

public instance [AddMonoidOps α] [NatCast α] [One α] [IsAddMonoidWithOne α] : IsAddMonoidWithOne (RsqrtD α r) where

variable [SemiringOps α] [IsSemiring α]
  [SemiringOps R] [IsSemiring R]
  [SMul R α] [AlgebraMap R α] [IsAlgebra R α]

public instance : IsSemigroup (RsqrtD α r) where
  mul_assoc a b c := by
    ext <;> dsimp
    · iterate 5 first|rw [add_mul]|rw[mul_add]|rw[smul_add]
      iterate 11 first|rw [mul_assoc]|rw [←smul_mul]|rw [mul_comm_smul]
      rw [add_comm_add]; congr 1
      rw [add_comm]
    · iterate 4 first|rw [add_mul]|rw[mul_add]|rw[smul_add]
      iterate 8 first|rw [mul_assoc]|rw [←smul_mul]|rw [mul_comm_smul]
      rw [add_comm_add]; congr 1
      rw [add_comm]

public instance : IsLawfulOne (RsqrtD α r) where
  mul_one a := by
    ext <;> dsimp <;> rw [mul_one, mul_zero]
    rw [add_zero]; rw [zero_add]
  one_mul a := by
    ext <;> dsimp <;> rw [one_mul]
    rw [smul_zero, zero_mul, add_zero]
    rw [zero_mul, add_zero]

public instance : Pow (RsqrtD α r) ℕ :=
  DefaultPowN.instPowNat
public instance : IsLawfulPowN (RsqrtD α r) :=
  DefaultPowN.instIsLawfulPowN

public instance : IsSemiring (RsqrtD α r) where
  mul_add k a b := by
    ext <;> dsimp <;> rw [mul_add, mul_add, add_comm_add]
  add_mul a b k := by
    ext <;> dsimp
    · rw [add_mul, smul_add, add_mul, add_comm_add]
    · rw [add_mul, add_mul, add_comm_add]
  mul_zero a := by
    ext <;> dsimp
    · rw [mul_zero, zero_add, mul_zero]
    · rw [mul_zero, mul_zero, add_zero]
  zero_mul a := by
    ext <;> dsimp
    · rw [zero_mul, zero_add, smul_zero, zero_mul]
    · rw [zero_mul, zero_mul, add_zero]

public instance [IsComm α] : IsComm (RsqrtD α r) where
  mul_comm a b := by
    ext <;> dsimp
    rw [mul_comm, ←smul_mul, ←smul_mul, mul_comm a.imag]
    rw [mul_comm, mul_comm a.imag, add_comm]

@[expose] public def ofReal : α ↪+* RsqrtD α r where
  toFun a := { real := a, imag := 0 }
  injective {a b} h := (RsqrtD.mk.inj h).left
  map_zero := rfl
  map_one := rfl
  map_add a b := by ext; dsimp; dsimp; rw [add_zero]
  map_mul a b := by ext <;> dsimp; rw [smul_zero, mul_zero, add_zero]; rw [mul_zero, zero_add, zero_mul]

@[simp] public theorem ofReal_real (a: α) : (ofReal (r := r) a).real = a := rfl
@[simp] public theorem ofReal_imag (a: α) : (ofReal (r := r) a).imag = 0 := rfl

public instance : AlgebraMap α (RsqrtD α r) where
  toRingHom := ofReal.toRingHom

@[simp] public theorem algebraMap_eq : (algebraMap α: α -> RsqrtD α r) = (ofReal (α := α): α -> _) := rfl

public instance [IsComm α] : IsAlgebra α (RsqrtD α r) where
  smul_def a b := by
    ext <;> dsimp; rw [smul_zero, zero_mul, add_zero]; rfl
    rw [zero_mul, add_zero]; rfl
  commutes _ _ := mul_comm _ _
