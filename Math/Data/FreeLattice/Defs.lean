module

public import Math.Order.Defs

import Math.Order.Monotone

namespace Math

inductive FreeLattice.Repr (α: Type*) where
| of (a: α)
| min (a b: Repr α)
| max (a b: Repr α)

inductive FreeLattice.Repr.LE {α: Type*} : Repr α -> Repr α -> Prop where
| le_refl (a: Repr α) : LE a a
| le_trans {a b c: Repr α} : LE a b -> LE b c -> LE a c
| left_le_max {a b: Repr α} : LE a (.max a b)
| right_le_max {a b: Repr α} : LE b (.max a b)
| max_le {a b k: Repr α} : LE a k -> LE b k -> LE (.max a b) k
| min_le_left {a b: Repr α} : LE (.min a b) a
| min_le_right {a b: Repr α} : LE (.min a b) b
| le_min {a b k: Repr α} : LE k a -> LE k b -> LE k (.min a b)

instance : LE (FreeLattice.Repr α) where
  le := FreeLattice.Repr.LE
instance : LT (FreeLattice.Repr α) where
  lt a b := a ≤ b ∧ ¬b ≤ a
instance : IsPreorder (FreeLattice.Repr α) where
  lt_iff_le_and_not_ge := Iff.rfl
  refl := FreeLattice.Repr.LE.le_refl
  htrans := FreeLattice.Repr.LE.le_trans
public def FreeLattice (α: Type*) := Quotient (Setoid.preorder (FreeLattice.Repr α))

namespace FreeLattice

def mk : FreeLattice.Repr α -> FreeLattice α := Quotient.mk _
public def ι : α -> FreeLattice α := mk ∘ .of

public protected def LE : FreeLattice α -> FreeLattice α -> Prop :=
  Quotient.lift₂ (· ≤ ·) <| by
    intro a b c d ac bd; simp
    apply Iff.intro
    intro h; exact trans ac.right (trans h bd.left)
    intro h; exact trans ac.left (trans h bd.right)


public protected def min : FreeLattice α -> FreeLattice α -> FreeLattice α :=
  Quotient.lift₂ (fun a b => mk (a.min b)) <| by
    intro a b c d ac bd; apply Quotient.sound
    apply And.intro
    apply Repr.LE.le_min
    apply Repr.LE.le_trans
    apply Repr.LE.min_le_left
    exact ac.left
    apply Repr.LE.le_trans
    apply Repr.LE.min_le_right
    exact bd.left
    apply Repr.LE.le_min
    apply Repr.LE.le_trans
    apply Repr.LE.min_le_left
    exact ac.right
    apply Repr.LE.le_trans
    apply Repr.LE.min_le_right
    exact bd.right
public protected def max : FreeLattice α -> FreeLattice α -> FreeLattice α :=
  Quotient.lift₂ (fun a b => mk (a.max b)) <| by
    intro a b c d ac bd; apply Quotient.sound
    apply And.intro
    apply Repr.LE.max_le
    apply Repr.LE.le_trans
    exact ac.left
    apply Repr.LE.left_le_max
    apply Repr.LE.le_trans
    exact bd.left
    apply Repr.LE.right_le_max
    apply Repr.LE.max_le
    apply Repr.LE.le_trans
    exact ac.right
    apply Repr.LE.left_le_max
    apply Repr.LE.le_trans
    exact bd.right
    apply Repr.LE.right_le_max

public instance : LE (FreeLattice α) where
  le := FreeLattice.LE
public instance : LT (FreeLattice α) where
  lt a b := a ≤ b ∧ ¬b ≤ a
public instance : Min (FreeLattice α) where
  min := FreeLattice.min
public instance : Max (FreeLattice α) where
  max := FreeLattice.max

public instance : IsLattice (FreeLattice α) where
  lt_iff_le_and_not_ge := Iff.rfl
  refl a := by
    induction a using Quotient.ind
    apply le_refl (α := Repr α)
  htrans {a b c} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    apply le_trans (α := Repr α)
  antisymm {a b} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    intro h g; apply Quotient.sound; constructor <;> assumption
  le_min {a b c} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    apply Repr.LE.le_min
  max_le {a b c} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    apply Repr.LE.max_le
  left_le_max {a b} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    apply Repr.LE.left_le_max
  right_le_max {a b} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    apply Repr.LE.right_le_max
  min_le_left {a b} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    apply Repr.LE.min_le_left
  min_le_right {a b} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    apply Repr.LE.min_le_right

variable {L: Type*} [LatticeOps L] [IsLattice L]

def preLift (f: α -> L) : Repr α -> L
| .of a => f a
| .min a b => preLift f a ⊓ preLift f b
| .max a b => preLift f a ⊔ preLift f b

theorem preLift_mono (f: α -> L) : IsMonotone (preLift f) := by
  intro a b h
  induction h with
  | le_refl => apply le_refl
  | le_trans => apply le_trans <;> assumption
  | left_le_max => apply left_le_max
  | right_le_max => apply right_le_max
  | min_le_left => apply min_le_left
  | min_le_right => apply min_le_right
  | le_min => apply le_min <;> assumption
  | max_le => apply max_le <;> assumption

public def lift : (α -> L) ≃ (FreeLattice α →L L) where
  toFun f := {
    toFun := Quotient.lift (preLift f) <| by
      intro a b ⟨_, _⟩
      apply le_antisymm <;> (apply preLift_mono; assumption)
    map_max (a b) := by
      induction a using Quotient.ind
      induction b using Quotient.ind
      rfl
    map_min (a b) := by
      induction a using Quotient.ind
      induction b using Quotient.ind
      rfl
  }
  invFun f := f ∘ ι
  leftInv := by
    intro f; ext a
    dsimp; induction a using Quotient.ind with | _ a =>
    change preLift (f ∘ ι) _ = f (mk a)
    induction a with
    | of => rfl
    | max a b =>
      show _ ⊔ _ = f (mk a ⊔ mk b);
      rw [map_max]; congr
    | min a b =>
      show _ ⊓ _ = f (mk a ⊓ mk b);
      rw [map_min]; congr
  rightInv := by intro f; ext a; rfl

@[simp] public theorem lift_ι (f: α -> L) (a: α) : lift f (ι a) = f a := by rfl

public theorem ι_inj [DecidableEq α] : Function.Injective (ι (α := α)) := by
  intro a b h
  let f := lift (fun x => if x = b then 0 else 1)
  have : f (ι b) = 0 := ite_eq_left rfl
  rw [←h] at this; unfold f at this
  simpa using this

@[induction_eliminator]
public theorem ind
  {motive: FreeLattice α -> Prop}
  (ι: ∀a, motive (ι a))
  (min: ∀a b, motive a -> motive b -> motive (a ⊓ b))
  (max: ∀a b, motive a -> motive b -> motive (a ⊔ b))
  (a: FreeLattice α) : motive a := by
  induction a using Quotient.ind with | _ a =>
  induction a with
  | of => apply ι
  | min => apply min (mk _) (mk _) <;> assumption
  | max => apply max (mk _) (mk _) <;> assumption

end FreeLattice
