module

public import Math.Algebra.MonoidWithZero.Order.Defs
public import Math.Algebra.Monoid.Defs.Hom

import Math.Algebra.Monoid.Order.Lemmas

namespace Math

@[ext] public structure Nonneg (α: Type*) [LE α] [Zero α] where
  val: α
  nonneg: 0 ≤ val

namespace Nonneg

attribute [coe] Nonneg.val

section

variable [LE α] [LT α] [Zero α]

public instance : Coe (Nonneg α) α where
  coe := Nonneg.val

public instance : LE (Nonneg α) where
  le a b := a.val ≤ b.val

public instance : LT (Nonneg α) where
  lt a b := a.val < b.val

def emb : Nonneg α ↪o α where
  toFun := Nonneg.val
  injective {_ _} h := by ext; assumption
  map_rel_iff := Iff.rfl
def embLt : (· < ·: Nonneg α -> Nonneg α -> Prop) ↪r (· < ·: α -> α -> Prop) where
  toFun := Nonneg.val
  injective {_ _} h := by ext; assumption
  map_rel_iff := Iff.rfl

public instance [IsPreorder α] : IsPreorder (Nonneg α) := {
  lift_refl emb, lift_trans emb with
  lt_iff_le_and_not_ge := lt_iff_le_and_not_ge (α := α)
}

public instance [IsPartialOrder α] : IsPartialOrder (Nonneg α) where
  antisymm _ _ h g := emb.inj (le_antisymm h g)

public instance [IsLinearOrder α] : IsLinearOrder (Nonneg α) := {
  lift_connected embLt with
}

public instance [IsPreorder α] : Zero (Nonneg α) where
  zero := {
    val := 0
    nonneg := le_refl _
  }

public instance [IsPreorder α] : Bot (Nonneg α) where
  bot := 0
public instance [IsPreorder α] : IsLawfulBot (Nonneg α) where
  bot_le a := a.nonneg

end

section

variable [AddMonoidOps α] [LE α] [LT α] [IsOrderedAddCommMonoid α]

public instance : Add (Nonneg α) where
  add a b := {
    val := a.val + b.val
    nonneg := by
      apply nonneg_add
      exact a.nonneg
      exact b.nonneg
  }

public instance : SMul ℕ (Nonneg α) where
  smul n a := {
    val := n • a.val
    nonneg := by
      apply nonneg_nsmul
      exact a.nonneg
  }

public instance : IsOrderedAddCommMonoid (Nonneg α) where
  add_comm _ _ := by ext; apply add_comm
  add_assoc _ _ _ := by ext; apply add_assoc
  add_zero _ := by ext; apply add_zero
  zero_add _ := by ext; apply zero_add
  zero_nsmul _ := by ext; apply zero_nsmul
  succ_nsmul _ _ := by ext; apply succ_nsmul
  add_le_add_left {_ _} h {_} := add_le_add_left (α := α) h _

instance [IsLeftAddCancel α] : IsLeftAddCancel (Nonneg α) where
  of_add_left {k a b} h := by
    ext; apply of_add_left
    exact congrArg val h
instance [IsRightAddCancel α] : IsRightAddCancel (Nonneg α) := inferInstance

end

section

variable [Zero α] [One α] [Mul α] [Pow α ℕ] [LE α] [LT α]
  [IsMonoid α] [IsOrderedZeroMul α]

public instance [IsZeroLEOne α] : One (Nonneg α) where
  one := {
    val := 1
    nonneg := zero_le_one _
  }

public instance : Mul (Nonneg α) where
  mul a b := {
    val := a.val * b.val
    nonneg := by
      apply nonneg_mul
      exact a.nonneg
      exact b.nonneg
  }

public instance [IsZeroLEOne α] : Pow (Nonneg α) ℕ where
  pow a n := {
    val := a.val ^ n
    nonneg := by
      apply nonneg_pown
      exact a.nonneg
  }

public instance [IsSemigroup α] : IsSemigroup (Nonneg α) where
  mul_assoc _ _ _ := by ext; apply mul_assoc
public instance [IsZeroLEOne α] [IsLawfulOne α] : IsLawfulOne (Nonneg α) where
  mul_one _ := by ext; apply mul_one
  one_mul _ := by ext; apply one_mul
public instance [IsPreorder α] [IsLawfulZeroMul α] : IsLawfulZeroMul (Nonneg α) where
  mul_zero _ := by ext; apply mul_zero
  zero_mul _ := by ext; apply zero_mul
public instance [IsZeroLEOne α] : IsMonoid (Nonneg α) where
  pown_zero _ := by ext; apply pown_zero
  pown_succ _ _ := by ext; apply pown_succ

public instance [IsComm α] : IsComm (Nonneg α) where
  mul_comm _ _ := by ext; apply mul_comm

public instance [IsZeroLEOne α] : IsZeroLEOne (Nonneg α) where
  zero_le_one := zero_le_one (α := α)

public instance [IsZeroLEOne α] [IsZeroNeOne α] : IsZeroNeOne (Nonneg α) where
  zero_ne_one h := zero_ne_one (α := α) (congrArg val h)

public instance [IsZeroLEOne α] [IsComm α] [IsOrderedZeroMul α] : IsOrderedCommMonoid (Nonneg α) where
  mul_le_mul_left {a b} h k := by
    apply mul_le_mul_of_nonneg_left (α := α)
    assumption
    exact k.nonneg

public instance [IsZeroLEOne α] [IsOrderedZeroMul α] : IsOrderedZeroMul (Nonneg α) where
  mul_le_mul_of_nonneg_left h k hk := by
    apply mul_le_mul_of_nonneg_left (α := α)
    assumption
    assumption
  mul_le_mul_of_nonneg_right h k hk := by
    apply mul_le_mul_of_nonneg_right (α := α)
    assumption
    assumption

public instance [IsPreorder α] [IsLawfulZeroMul α] [IsLeftCancel₀ α] : IsLeftCancel₀ (Nonneg α) where
  of_mul_left₀ {k a b} k_ne_zero h := by
    ext; apply of_mul_left₀
    intro h; apply k_ne_zero; ext; assumption
    apply congrArg val h

public instance [IsPreorder α] [IsLawfulZeroMul α] [IsRightCancel₀ α] : IsRightCancel₀ (Nonneg α) where
  of_mul_right₀ {k a b} k_ne_zero h := by
    ext; apply of_mul_right₀
    intro h; apply k_ne_zero; ext; assumption
    apply congrArg val h

end

end Nonneg
