module

public import Math.Algebra.Monoid.Set.Defs
public import Math.Algebra.GroupWithZero.Defs.Basic
import Math.Algebra.GroupWithZero.Defs.Lemmas


namespace Math

public abbrev MemInv? [Zero α] [CheckedInv? α] [SetLike S α] (s: S) : Prop :=
  ∀{a: α} (ha: a ≠ 0), a ∈ s -> a⁻¹? ∈ s

public class IsMemInv? (S α: Type*) [SetLike S α] [Zero α] [CheckedInv? α] where
  mem_inv? (s: S) : MemInv? s := by intro s; exact s.mem_inv?

export IsMemInv? (mem_inv?)

public structure SubgroupWithZero (α: Type*) [Zero α] [One α] [CheckedInv? α] [Mul α] extends Submonoid α where
  protected mem_zero : MemZero toSet
  protected mem_inv? : MemInv? toSet

public instance [Zero α] [One α] [CheckedInv? α] [Mul α] : SetLike (SubgroupWithZero α) α where

public instance [Zero α] [One α] [CheckedInv? α] [Mul α] : IsMemOne (SubgroupWithZero α) α where
public instance [Zero α] [One α] [CheckedInv? α] [Mul α] : IsMemZero (SubgroupWithZero α) α where
public instance [Zero α] [One α] [CheckedInv? α] [Mul α] : IsMemInv? (SubgroupWithZero α) α where
public instance [Zero α] [One α] [CheckedInv? α] [Mul α] : IsMemMul (SubgroupWithZero α) α where

namespace MemInv?

public theorem copy [Zero α] [CheckedInv? α] [SetLike S α] [IsMemInv? S α]
  (u: Set α) (h: ∃s: S, u = s) : MemInv? u := by
  obtain ⟨s, rfl⟩ := h
  exact mem_inv? s

public theorem copy' [Zero α] [CheckedInv? α] [SetLike S α] [IsMemInv? S α]
  {s: S} {u: Set α} (h: ∀x, x ∈ s ↔ x ∈ u) : MemInv? u := by
  intro a a_ne_zero ha
  apply (h _).mp
  apply mem_inv?
  apply (h _).mpr; assumption

end MemInv?

namespace SubgroupWithZero

variable [Zero α] [One α] [CheckedInv? α] [Mul α]

inductive Closure [Mul α] (U: Set α) : α -> Prop where
| of {a: α} : a ∈ U -> Closure U a
| zero : Closure U 0
| one : Closure U 1
| inv {a: α} (ha: a ≠ 0) : Closure U a -> Closure U (a⁻¹?)
| mul {a b: α} : Closure U a -> Closure U b -> Closure U (a * b)

public def closure (U: Set α) : SubgroupWithZero α where
  toSet := { Mem := Closure U }
  mem_zero := Closure.zero
  mem_one := Closure.one
  mem_inv? := Closure.inv
  mem_mul := Closure.mul

public theorem sub_closure {U: Set α} : U ⊆ closure U := fun _ => Closure.of
public theorem of_mem_closure [SetLike S α] [IsMemZero S α] [IsMemOne S α] [IsMemInv? S α] [IsMemMul S α]
  (U: Set α) (s: S) (h: U ⊆ s) : ∀x ∈ closure U, x ∈ s := by
  intro x hx
  induction hx with
  | of => apply h; assumption
  | zero => apply mem_zero
  | one => apply mem_one
  | inv => apply mem_inv? <;> assumption
  | mul => apply mem_mul <;> assumption

public instance : Top (SubgroupWithZero α) where
   top := {
    toSet := ⊤
    mem_zero := True.intro
    mem_one := True.intro
    mem_inv? _ _ := True.intro
    mem_mul _ _ := True.intro
   }

public instance instBot {α: Type*} [GroupWithZeroOps α] [IsGroupWithZero α] : Bot (SubgroupWithZero α) where
   bot := {
    toSet := {0, 1}
    mem_zero := by left; rfl
    mem_one := by right; rfl
    mem_inv? {a} a_ne_zero ha := by
      rcases ha with rfl | rfl
      contradiction; rw [one_inv?]; right; rfl
    mem_mul {a b} := by
      intro ha hb
      rcases ha with rfl | rfl <;>
      rcases hb with rfl | rfl <;>
      simp [mul_zero, mul_one]
   }

public theorem bot_sub {α: Type*} [GroupWithZeroOps α] [IsGroupWithZero α] (a: SubgroupWithZero α) : ⊥ ⊆ a := by
  intro x h
  rcases h with rfl | rfl
  apply mem_zero a
  apply mem_one a
public theorem sub_top (a: SubgroupWithZero α) : a ⊆ ⊤ := fun _ _ => True.intro

variable [GroupOps G] [IsGroup G]

section

variable [SetLike S α] [IsMemZero S α] [IsMemOne S α] [IsMemInv? S α] [IsMemMul S α]

@[expose] public def of (s: S) : SubgroupWithZero α where
  toSet := s
  mem_zero := mem_zero s
  mem_one := mem_one s
  mem_inv? := mem_inv? s
  mem_mul := mem_mul s
@[expose] public def copy (s: S) (u: Set α) (hu: ∀x, x ∈ s ↔ x ∈ u) : SubgroupWithZero α where
  toSet := u
  mem_zero := MemZero.copy' hu
  mem_one := MemOne.copy' hu
  mem_inv? := MemInv?.copy' hu
  mem_mul := MemMul.copy' hu

@[simp] public theorem mem_of {s: S} : ∀{x}, x ∈ of s ↔ x ∈ s := Iff.rfl
@[simp] public theorem mem_copy {s: S} {u: Set α} {hu} : ∀{x}, x ∈ copy s u hu ↔ x ∈ s := (hu _).symm

end

end SubgroupWithZero

variable {S α: Type*} [SetLike S α]

public theorem mem_powz?
  [GroupWithZeroOps α] [IsGroupWithZero α]
  [IsMemOne S α] [IsMemInv? S α] [IsMemMul S α]
  (a: α) (n: ℤ) (h: 0 ≤ n ∨ a ≠ 0) (s: S) : a ∈ s -> a ^? n ∈ s := by
  intro h
  cases n with
  | ofNat n => dsimp; rw [powz?_ofNat]; apply mem_pown; assumption
  | negSucc n => rw [powz?_negSucc]; apply mem_pown; apply mem_inv?; assumption; invert_tactic

public theorem mem_div?
  [Zero α] [CheckedInv? α] [Mul α] [CheckedDiv? α] [IsLawfulDiv? α]
  [IsMemInv? S α] [IsMemMul S α]
  (a b: α) (h: b ≠ 0) (s: S) : a ∈ s -> b ∈ s -> a /? b ∈ s := by
  intro ha hb; rw [div?_eq_mul_inv?]
  apply mem_mul; assumption
  apply mem_inv?; assumption

public theorem subtype_val_ne_zero [Zero α] [IsMemZero S α] (s: S) (a: s) (h: a ≠ 0) : a.val ≠ 0 := by
  intro g; apply h; ext; assumption

macro_rules
| `(tactic|invert_tactic_trivial) => `(tactic|apply subtype_val_ne_zero <;> assumption)

public instance [Zero α] [CheckedInv? α] [IsMemZero S α] [IsMemInv? S α] (s: S) : CheckedInv? s where
  checked_inv a ha := {
    val := a.val⁻¹?
    property := mem_inv? s _ a.property
  }

@[simp] public theorem subtype_inv? [Zero α] [CheckedInv? α] [IsMemZero S α] [IsMemInv? S α] {s: S} (a: (s: Type _)) (h: a ≠ 0) : (a⁻¹?: (s: Type _)).val = a.val⁻¹? := rfl

section

variable [GroupWithZeroOps α] [IsGroupWithZero α] [IsMemZero S α] [IsMemOne S α] [IsMemInv? S α] [IsMemMul S α]

public instance (s: S) : CheckedZPow? s where
  checked_pow a n h := {
    val := a.val ^? n
    property := mem_powz? _ n _ s a.property
  }

public instance (s: S) : CheckedDiv? s where
  checked_div a b h := {
    val := a.val /? b.val
    property := mem_div? _ _ _ s a.property b.property
  }

public instance (s: S) : GroupWithZeroOps s where

public instance (s: S) : IsGroupWithZero s where
  zero_ne_one h := zero_ne_one (congrArg Subtype.val h)
  div?_eq_mul_inv? _ _ _ := by ext; apply div?_eq_mul_inv?
  powz?_ofNat _ _ := by ext; apply powz?_ofNat
  powz?_negSucc _ _ _ := by ext; apply powz?_negSucc
  inv?_mul_cancel _ _ := by ext; apply inv?_mul_cancel

end
