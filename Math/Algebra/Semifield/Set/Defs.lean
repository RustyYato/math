module

public import Math.Algebra.Semifield.Defs.Basic
public import Math.Algebra.Semiring.Set.Defs
public import Math.Algebra.GroupWithZero.Set.Defs

namespace Math

public structure Subsemifield (α: Type*)
  [Zero α] [One α] [Add α] [Mul α] [CheckedInv? α]
  extends Subsemiring α, SubgroupWithZero α where

section

variable [Zero α] [One α] [Add α] [Mul α] [CheckedInv? α]

public instance : SetLike (Subsemifield α) α where
public instance : IsMemZero (Subsemifield α) α where
public instance : IsMemOne (Subsemifield α) α where
public instance : IsMemAdd (Subsemifield α) α where
public instance : IsMemMul (Subsemifield α) α where
public instance : IsMemInv? (Subsemifield α) α where

end

namespace Subsemifield

variable [Zero α] [One α] [Add α] [Mul α] [CheckedInv? α]

inductive Closure [Mul α] (U: Set α) : α -> Prop where
| of {a: α} : a ∈ U -> Closure U a
| zero : Closure U 0
| one : Closure U 1
| inv {a: α} (ha: a ≠ 0) : Closure U a -> Closure U (a⁻¹?)
| add {a b: α} : Closure U a -> Closure U b -> Closure U (a + b)
| mul {a b: α} : Closure U a -> Closure U b -> Closure U (a * b)

public def closure (U: Set α) : Subsemifield α where
  toSet := { Mem := Closure U }
  mem_zero := Closure.zero
  mem_one := Closure.one
  mem_inv? := Closure.inv
  mem_add := Closure.add
  mem_mul := Closure.mul

public theorem sub_closure {U: Set α} : U ⊆ closure U := fun _ => Closure.of
public theorem of_mem_closure [SetLike S α] [IsMemZero S α] [IsMemOne S α] [IsMemInv? S α] [IsMemAdd S α] [IsMemMul S α]
  (U: Set α) (s: S) (h: U ⊆ s) : ∀x ∈ closure U, x ∈ s := by
  intro x hx
  induction hx with
  | of => apply h; assumption
  | zero => apply mem_zero
  | one => apply mem_one
  | inv => apply mem_inv? <;> assumption
  | add => apply mem_add <;> assumption
  | mul => apply mem_mul <;> assumption

public instance : Top (Subsemifield α) where
   top := {
    toSet := ⊤
    mem_zero := True.intro
    mem_one := True.intro
    mem_inv? _ _ := True.intro
    mem_add _ _ := True.intro
    mem_mul _ _ := True.intro
   }

public theorem sub_top (a: Subsemifield α) : a ⊆ ⊤ := fun _ _ => True.intro

variable [GroupOps G] [IsGroup G]

section

variable [SetLike S α] [IsMemZero S α] [IsMemOne S α] [IsMemInv? S α] [IsMemAdd S α] [IsMemMul S α]

@[expose] public def of (s: S) : Subsemifield α where
  toSet := s
  mem_zero := mem_zero s
  mem_one := mem_one s
  mem_inv? := mem_inv? s
  mem_add := mem_add s
  mem_mul := mem_mul s
@[expose] public def copy (s: S) (u: Set α) (hu: ∀x, x ∈ s ↔ x ∈ u) : Subsemifield α where
  toSet := u
  mem_zero := MemZero.copy' hu
  mem_one := MemOne.copy' hu
  mem_inv? := MemInv?.copy' hu
  mem_add := MemAdd.copy' hu
  mem_mul := MemMul.copy' hu

@[simp] public theorem mem_of {s: S} : ∀{x}, x ∈ of s ↔ x ∈ s := Iff.rfl
@[simp] public theorem mem_copy {s: S} {u: Set α} {hu} : ∀{x}, x ∈ copy s u hu ↔ x ∈ s := (hu _).symm

end

end Subsemifield

variable {S α: Type*} [SetLike S α]

section

public instance [Zero α] [Mul α] [IsMemZero S α] [IsMemMul S α] [NoZeroDivisors α] (s: S) : NoZeroDivisors s where
  of_mul_eq_zero := by
    intro a b h
    rcases of_mul_eq_zero (congrArg Subtype.val h) with h | h
    left; ext; assumption
    right; ext; assumption

variable [SemifieldOps α] [IsSemifield α] [IsMemZero S α] [IsMemOne S α] [IsMemInv? S α] [IsMemAdd S α] [IsMemMul S α]

public instance (s: S) : SemifieldOps s where

public instance (s: S) : IsSemifield s where

end
