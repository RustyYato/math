module

public import Math.Data.FreeLattice.Defs

namespace Math

public structure LifetimeContext where
  params: ℕ
  IsSubtype : Fin params -> Fin params -> Prop

variable (ctx: LifetimeContext) in inductive LifetimeContext.LE : FreeLattice (Fin ctx.params) -> FreeLattice (Fin ctx.params) -> Prop where
| trans {a b c: FreeLattice (Fin ctx.params)} : LE a b -> LE b c -> LE a c
| of {a b: FreeLattice (Fin ctx.params)} : a ≤ b -> LE a b
| subtype {a b: Fin ctx.params} : ctx.IsSubtype a b -> LE (.ι a) (.ι b)
| left_le_max {a b: FreeLattice (Fin ctx.params)} : LE a (a ⊔ b)
| right_le_max {a b: FreeLattice (Fin ctx.params)} : LE b (a ⊔ b)
| max_le {a b k: FreeLattice (Fin ctx.params)} : LE a k -> LE b k -> LE (a ⊔ b) k
| min_le_left {a b: FreeLattice (Fin ctx.params)} : LE (a ⊓ b) a
| min_le_right {a b: FreeLattice (Fin ctx.params)} : LE (a ⊓ b) b
| le_min {a b k: FreeLattice (Fin ctx.params)} : LE k a -> LE k b -> LE k (a ⊓ b)

instance LifetimeContext.setoid (ctx: LifetimeContext) : Setoid (FreeLattice (Fin ctx.params)) where
  r a b := ctx.LE a b ∧ ctx.LE b a
  iseqv := {
    refl _ := ⟨.of (le_refl _), .of (le_refl _)⟩
    symm := And.symm
    trans h g := ⟨h.left.trans g.left, g.right.trans h.right⟩
  }

public def Lifetime (ctx: LifetimeContext) := Quotient ctx.setoid

namespace Lifetime

def mk (ctx: LifetimeContext) : FreeLattice (Fin ctx.params) -> Lifetime ctx := Quotient.mk _

public def ι (ctx: LifetimeContext) : Fin ctx.params -> Lifetime ctx := mk ctx ∘ FreeLattice.ι

public protected def le {ctx: LifetimeContext} : Lifetime ctx -> Lifetime ctx -> Prop :=
  Quotient.lift₂ ctx.LE <| by
    intro a b c d ac bd; simp
    apply Iff.intro
    intro h; exact ac.right.trans (.trans h bd.left)
    intro h; exact ac.left.trans (.trans h bd.right)

public protected def min {ctx: LifetimeContext} : Lifetime ctx -> Lifetime ctx -> Lifetime ctx :=
  Quotient.lift₂ (fun a b => mk _ (a ⊓ b)) <| by
    intro a b c d ac bd
    apply Quotient.sound
    apply And.intro
    apply LifetimeContext.LE.le_min
    apply LifetimeContext.LE.trans
    apply LifetimeContext.LE.min_le_left
    exact ac.left
    apply LifetimeContext.LE.trans
    apply LifetimeContext.LE.min_le_right
    exact bd.left
    apply LifetimeContext.LE.le_min
    apply LifetimeContext.LE.trans
    apply LifetimeContext.LE.min_le_left
    exact ac.right
    apply LifetimeContext.LE.trans
    apply LifetimeContext.LE.min_le_right
    exact bd.right
public protected def max : Lifetime ctx -> Lifetime ctx -> Lifetime ctx :=
  Quotient.lift₂ (fun a b => mk _ (a ⊔ b)) <| by
    intro a b c d ac bd; apply Quotient.sound
    apply And.intro
    apply LifetimeContext.LE.max_le
    apply LifetimeContext.LE.trans
    exact ac.left
    apply LifetimeContext.LE.left_le_max
    apply LifetimeContext.LE.trans
    exact bd.left
    apply LifetimeContext.LE.right_le_max
    apply LifetimeContext.LE.max_le
    apply LifetimeContext.LE.trans
    exact ac.right
    apply LifetimeContext.LE.left_le_max
    apply LifetimeContext.LE.trans
    exact bd.right
    apply LifetimeContext.LE.right_le_max

public instance : LE (Lifetime ctx) where
  le := Lifetime.le
public instance : LT (Lifetime ctx) where
  lt a b := a ≤ b ∧ ¬b ≤ a
public instance : Min (Lifetime ctx) where
  min := Lifetime.min
public instance : Max (Lifetime ctx) where
  max := Lifetime.max

public instance : IsLattice (Lifetime ctx) where
  lt_iff_le_and_not_ge := Iff.rfl
  refl a := by
    induction a using Quotient.ind
    apply LifetimeContext.LE.of
    apply le_refl
  htrans {a b c} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    apply LifetimeContext.LE.trans
  antisymm {a b} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    intro h g; apply Quotient.sound; constructor <;> assumption
  le_min {a b c} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    apply LifetimeContext.LE.le_min
  max_le {a b c} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    apply LifetimeContext.LE.max_le
  left_le_max {a b} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    apply LifetimeContext.LE.left_le_max
  right_le_max {a b} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    apply LifetimeContext.LE.right_le_max
  min_le_left {a b} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    apply LifetimeContext.LE.min_le_left
  min_le_right {a b} := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    apply LifetimeContext.LE.min_le_right

public theorem ι_le_ι {ctx: LifetimeContext} {a b: Fin ctx.params} :
  ctx.IsSubtype a b -> ι ctx a ≤ ι ctx b := LifetimeContext.LE.subtype

@[induction_eliminator]
public theorem ind
  {motive: Lifetime ctx -> Prop}
  (ι: ∀a, motive (ι _ a))
  (min: ∀a b, motive a -> motive b -> motive (a ⊓ b))
  (max: ∀a b, motive a -> motive b -> motive (a ⊔ b))
  (a: Lifetime ctx) : motive a := by
  induction a using Quotient.ind with | _ a =>
  induction a with
  | ι => apply ι
  | min => apply min (mk _ _) (mk _ _) <;> assumption
  | max => apply max (mk _ _) (mk _ _) <;> assumption

variable [LatticeOps L] [IsLattice L]

theorem preLift_monotone {ctx: LifetimeContext} (f: { f: Fin ctx.params -> L // ∀a b, ctx.IsSubtype a b -> f a ≤ f b })
  {a b}:
  ctx.LE a b -> FreeLattice.lift f.val a ≤ FreeLattice.lift f.val b := by
  intro h; induction h with
  | trans => apply le_trans <;> assumption
  | of => apply map_rel; assumption
  | subtype => simp; apply f.property; assumption
  | left_le_max =>
    rw [map_max]
    apply left_le_max
  | right_le_max =>
    rw [map_max]
    apply right_le_max
  | max_le =>
    rw [map_max]
    apply max_le <;> assumption
  | min_le_left =>
    rw [map_min]
    apply min_le_left
  | min_le_right =>
    rw [map_min]
    apply min_le_right
  | le_min =>
    rw [map_min]
    apply le_min <;> assumption

def preLift {ctx: LifetimeContext} (f: { f: Fin ctx.params -> L // ∀a b, ctx.IsSubtype a b -> f a ≤ f b }): Lifetime ctx →L L where
  toFun := Quotient.lift (FreeLattice.lift f.val) <| by
    intro a b ⟨a_le_b, b_le_a⟩
    apply le_antisymm
    apply preLift_monotone; assumption
    apply preLift_monotone; assumption
  map_max a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    apply map_max (FreeLattice.lift _)
  map_min a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    apply map_min (FreeLattice.lift _)

@[simp] theorem apply_preLift {ctx: LifetimeContext} (f: { f: Fin ctx.params -> L // ∀a b, ctx.IsSubtype a b -> f a ≤ f b }) {a: Fin ctx.params} :
  preLift f (ι _ a) = f.val a := by
  apply FreeLattice.lift_ι

public def lift {ctx: LifetimeContext} : { f: Fin ctx.params -> L // ∀a b, ctx.IsSubtype a b -> f a ≤ f b } ≃ (Lifetime ctx →L L) where
  toFun := preLift
  invFun f := {
    val := f ∘ ι _
    property a b h := by
      dsimp
      apply map_rel
      apply ι_le_ι
      assumption
  }
  leftInv := by
    intro f; ext a
    simp
    induction a with
    | ι => simp
    | min => rw [map_min, map_min]; congr
    | max => rw [map_max, map_max]; congr
  rightInv := by intro f; ext a; simp

@[simp] public theorem lift_ι {ctx: LifetimeContext} (f: { f: Fin ctx.params -> L // ∀a b, ctx.IsSubtype a b -> f a ≤ f b }) (a: Fin ctx.params) :
  lift f (ι _ a) = f.val a := by
  change (FreeLattice.lift _ _) = _
  simp

end Lifetime
