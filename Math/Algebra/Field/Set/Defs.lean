module

public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Ring.Set.Defs
public import Math.Algebra.Semifield.Set.Defs

namespace Math

public structure Subfield (α: Type*)
  [Zero α] [One α] [Add α] [Mul α] [Neg α] [CheckedInv? α]
  extends Subring α, Subsemifield α where

section

variable [Zero α] [One α] [Add α] [Mul α] [Neg α] [CheckedInv? α]

public instance : SetLike (Subfield α) α where
public instance : IsMemZero (Subfield α) α where
public instance : IsMemOne (Subfield α) α where
public instance : IsMemAdd (Subfield α) α where
public instance : IsMemMul (Subfield α) α where
public instance : IsMemNeg (Subfield α) α where
public instance : IsMemInv? (Subfield α) α where

end

namespace Subfield

variable [Zero α] [One α] [Add α] [Mul α] [Neg α] [CheckedInv? α]

inductive Closure [Mul α] (U: Set α) : α -> Prop where
| of {a: α} : a ∈ U -> Closure U a
| zero : Closure U 0
| one : Closure U 1
| neg {a: α} : Closure U a -> Closure U (-a)
| inv {a: α} (ha: a ≠ 0) : Closure U a -> Closure U (a⁻¹?)
| add {a b: α} : Closure U a -> Closure U b -> Closure U (a + b)
| mul {a b: α} : Closure U a -> Closure U b -> Closure U (a * b)

public def closure (U: Set α) : Subfield α where
  toSet := { Mem := Closure U }
  mem_zero := Closure.zero
  mem_one := Closure.one
  mem_neg := Closure.neg
  mem_inv? := Closure.inv
  mem_add := Closure.add
  mem_mul := Closure.mul

public theorem sub_closure {U: Set α} : U ⊆ closure U := fun _ => Closure.of
public theorem of_mem_closure [SetLike S α] [IsMemZero S α] [IsMemOne S α] [IsMemNeg S α] [IsMemInv? S α] [IsMemAdd S α] [IsMemMul S α]
  (U: Set α) (s: S) (h: U ⊆ s) : ∀x ∈ closure U, x ∈ s := by
  intro x hx
  induction hx with
  | of => apply h; assumption
  | zero => apply mem_zero
  | one => apply mem_one
  | neg => apply mem_neg <;> assumption
  | inv => apply mem_inv? <;> assumption
  | add => apply mem_add <;> assumption
  | mul => apply mem_mul <;> assumption

public instance : Top (Subfield α) where
   top := {
    toSet := ⊤
    mem_zero := True.intro
    mem_one := True.intro
    mem_neg _ := True.intro
    mem_inv? _ _ := True.intro
    mem_add _ _ := True.intro
    mem_mul _ _ := True.intro
   }

public theorem sub_top (a: Subfield α) : a ⊆ ⊤ := fun _ _ => True.intro

variable [GroupOps G] [IsGroup G]

section

variable [SetLike S α] [IsMemZero S α] [IsMemOne S α] [IsMemNeg S α] [IsMemInv? S α] [IsMemAdd S α] [IsMemMul S α]

@[expose] public def of (s: S) : Subfield α where
  toSet := s
  mem_zero := mem_zero s
  mem_one := mem_one s
  mem_neg := mem_neg s
  mem_inv? := mem_inv? s
  mem_add := mem_add s
  mem_mul := mem_mul s
@[expose] public def copy (s: S) (u: Set α) (hu: ∀x, x ∈ s ↔ x ∈ u) : Subfield α where
  toSet := u
  mem_zero := MemZero.copy' hu
  mem_one := MemOne.copy' hu
  mem_neg := MemNeg.copy' hu
  mem_inv? := MemInv?.copy' hu
  mem_add := MemAdd.copy' hu
  mem_mul := MemMul.copy' hu

@[simp] public theorem mem_of {s: S} : ∀{x}, x ∈ of s ↔ x ∈ s := Iff.rfl
@[simp] public theorem mem_copy {s: S} {u: Set α} {hu} : ∀{x}, x ∈ copy s u hu ↔ x ∈ s := (hu _).symm

end

end Subfield

variable {S α: Type*} [SetLike S α]

section

variable [FieldOps α] [IsField α] [IsMemZero S α] [IsMemOne S α] [IsMemNeg S α] [IsMemInv? S α] [IsMemAdd S α] [IsMemMul S α]

public instance (s: S) : FieldOps s where

public instance (s: S) : IsField s where

end
