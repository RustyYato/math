module

public import Math.Order.Filter.Defs

namespace Math

public structure Filter (α: Type*) extends toOrder : Order.Filter (Set α) where
  ofOrder ::

namespace Filter

public instance : Membership (Set α) (Filter α) where
  mem F a := a ∈ F.toOrder

public instance : LE (Filter α) where
  le a b := ∀x ∈ b, x ∈ a
public instance : LT (Filter α) where
  lt a b := a ≤ b ∧ ¬b ≤ a

public def eqv : Order.Filter (Set α) ≃o Filter α where
  toFun := ofOrder
  invFun := toOrder
  leftInv _ := rfl
  rightInv _ := rfl
  map_rel_iff := Iff.rfl

public instance : IsPartialOrder (Filter α) where
  lt_iff_le_and_not_ge := lt_iff_le_and_not_ge (α := Order.Filter _)
  refl _ := le_refl (α := Order.Filter _) _
  htrans := le_trans (α := Order.Filter _)
  antisymm {a b} h g := by exact eqv.symm.inj (le_antisymm h g)

public def gi : GaloisInsertion (Filter.ofOrder (α := α)) Filter.toOrder where
  gc := eqv.toGc
  le_l_u := le_refl

public instance : GaloisConnection.CompleteLattice (Filter α) :=
  gi.instCompleteLattice

public instance : SetLike (Filter α) (Set α) where

public theorem mem_super {s t: Set α} {f: Filter α} :
  s ∈ f -> s ⊆ t -> t ∈ f := Order.Filter.mem_ge _
public theorem mem_inter {s t: Set α} {f: Filter α} :
  s ∈ f -> t ∈ f -> s ∩ t ∈ f := Order.Filter.mem_min _

public def generate (U: Set (Set α)) : Filter α := eqv (Order.Filter.generate U)

public theorem generate_of (U: Set (Set α)) : U ⊆ generate U := Order.Filter.generate_of _
public theorem of_generate (U: Set (Set α)) (f: Filter α) (hf: U ⊆ f) : generate U ⊆ f :=
  Order.Filter.of_generate _ _ hf

@[expose] public def copy (f: Filter α) (U: Set (Set α)) (h: ∀x, x ∈ f ↔ x ∈ U) : Filter α where
  toSet := U
  mem_min {a b} ha hb := by apply (h _).mp; apply mem_inter <;> (apply (h _).mpr; assumption)
  mem_ge {a b} ha hb := by apply (h _).mp; apply mem_super; apply (h _).mpr; assumption; assumption

public theorem copy_eq (f: Filter α) (U: Set (Set α)) (h: ∀x, x ∈ f ↔ x ∈ U) : copy f U h = f := by
  obtain ⟨f⟩ := f; unfold copy; congr
  symm; ext; apply h

@[expose] public def IsProper (a: Filter α) : Prop := a.toSet.Nonempty

public theorem IsProper.lt_top {a: Filter α} (ha: a.IsProper) : a < ⊤ := by
  apply And.intro; apply le_top
  intro hx; obtain ⟨a, ha⟩ := ha
  exact hx a ha

section Principal

@[expose] public def principal : Set α →o Filter α :=
  eqv.toRelHom.comp Order.Filter.principal

scoped notation "𝓟" => Filter.principal

@[simp] public theorem mem_principal {s t : Set α} : s ∈ 𝓟 t ↔ t ≤ s := Order.Filter.mem_principal

public theorem IsProper.principal (a: Set α) : (𝓟 a).IsProper := Order.Filter.IsProper.principal _

public theorem mem_principal_self {a: Set α} : a ∈ 𝓟 a := by
  apply mem_principal.mpr; rfl

public theorem le_principal_iff {s: Set α} : f ≤ 𝓟 s ↔ s ∈ f := by
  apply Iff.intro
  intro h
  apply h
  apply mem_principal_self
  intro h x hx
  have := mem_principal.mp hx
  apply mem_super
  assumption
  assumption

public instance : Pure Filter where
  pure a := (𝓟 {a}).copy { Mem s := a ∈ s } <| by
    intro x; simp
    apply Iff.intro
    intro h; apply h; rfl
    intro h y rfl; assumption

public theorem pure_eq_principal (a: α) : pure a = 𝓟 {a} := copy_eq _ _ _

public theorem mem_pure_iff (a: α) : ∀{x}, x ∈ (pure a: Filter α) ↔ a ∈ x := Iff.rfl

end Principal

@[expose] public def map (f: α -> β) (F: Filter α) : Filter β where
  toSet := F.toSet.preimage (Set.preimage f)
  mem_min {a b} ha hb := by
    show Set.preimage f a ∩ (Set.preimage f b) ∈ F
    apply F.mem_inter
    assumption
    assumption
  mem_ge {a b} ha a_le_b := by
    show Set.preimage f b ∈ F
    apply F.mem_super ha
    intro; apply a_le_b

@[expose] public def TendsTo (f: α -> β) (l₁: Filter α) (l₂: Filter β) := l₁.map f ≤ l₂

@[expose] public def comap (f: α -> β) (F: Filter β) : Filter α where
  toSet := { Mem s := ∃t ∈ F, t.preimage f ⊆ s }
  mem_min {a b} ha hb := by
    obtain ⟨ta, ta_mem, ha⟩ := ha
    obtain ⟨tb, tb_mem, hb⟩ := hb
    refine ⟨ta ∩ tb, ?_, ?_⟩
    apply F.mem_inter <;> assumption
    intro x hx
    apply And.intro
    apply ha; exact hx.left
    apply hb; exact hx.right
  mem_ge {a b} ha a_le_b := by
    obtain ⟨t, t_mem, ha⟩ := ha
    refine ⟨t, t_mem, ?_⟩
    apply Set.sub_trans ha a_le_b

@[expose] public def coprod (A: Filter α) (B: Filter β) : Filter (α × β) :=
  A.comap Prod.fst ⊔ B.comap Prod.snd

@[expose] public def prod (A: Filter α) (B: Filter β) : Filter (α × β) :=
  A.comap Prod.fst ⊓ B.comap Prod.snd

@[expose] public def pi {ι: Type*} {α: ι -> Type*} (F: ∀i, Filter (α i)) : Filter (∀i, α i) :=
  ⨅i, (F i).comap (· i)

@[expose] public def cosum (A: Filter α) (B: Filter β) : Filter (α ⊕ β) :=
  A.map Sum.inl ⊓ B.map Sum.inr

@[expose] public def sum (A: Filter α) (B: Filter β) : Filter (α ⊕ β) :=
  A.map Sum.inl ⊔ B.map Sum.inr

@[expose] public def sigma {ι: Type*} {α: ι -> Type*} (F: ∀i, Filter (α i)) : Filter (Σi, α i) :=
  ⨆i, (F i).map (⟨i, ·⟩)

@[expose] public def Eventually (P: α -> Prop) (F: Filter α) : Prop :=
  Set.mk P ∈ F

section Syntax

open Lean
open TSyntax.Compat
syntax "∀ᶠ " ident+ (" : " term)? " in " term ", " term : term

macro_rules
  | `(∀ᶠ $x:ident in $f, $r) =>
      `(Filter.Eventually (fun $x => $r) $f)
  | `(∀ᶠ $x:ident : $t in $f, $r) =>
      `(Filter.Eventually (fun ($x : $t) => $r) $f)
  | `(∀ᶠ $x:ident $y:ident $ys:ident* $[: $t]? in $f, $r) =>
      `(∀ᶠ $x:ident $[: $t]? in $f, ∀ᶠ $y:ident $ys* $[: $t]? in $f, $r)

@[app_unexpander Filter.Eventually]
public meta def unexpandEventually : Lean.PrettyPrinter.Unexpander
  | `($_ (fun $x:ident => $r) $f) => `(∀ᶠ $x:ident in $f, $r)
  | `($_ (fun ($x:ident : $t) => $r) $f) => `(∀ᶠ $x:ident : $t in $f, $r)
  | _ => throw ()

end Syntax

-- notation "∀ᶠ "  " in "f", "r:(scoped p => Filter.Eventually p f) => r

@[expose] public def Frequently (P: α -> Prop) (F: Filter α) : Prop :=
  ¬∀ᶠ x in F, ¬P x

section Syntax

open Lean
open TSyntax.Compat
syntax "∃ᶠ " ident+ (" : " term)? " in " term ", " term : term

macro_rules
  | `(∃ᶠ $x:ident in $f, $r) =>
      `(Filter.Frequently (fun $x => $r) $f)
  | `(∃ᶠ $x:ident : $t in $f, $r) =>
      `(Filter.Frequently (fun ($x : $t) => $r) $f)
  | `(∃ᶠ $x:ident $y:ident $ys:ident* $[: $t]? in $f, $r) =>
      `(∃ᶠ $x:ident $[: $t]? in $f, ∃ᶠ $y:ident $ys* $[: $t]? in $f, $r)

@[app_unexpander Filter.Frequently]
public meta def unexpandFrequently : Lean.PrettyPrinter.Unexpander
  | `($_ (fun $x:ident => $r) $f) => `(∃ᶠ $x:ident in $f, $r)
  | `($_ (fun ($x:ident : $t) => $r) $f) => `(∃ᶠ $x:ident : $t in $f, $r)
  | _ => throw ()

end Syntax

@[expose] public def EventuallyEq (f g: α -> β) (F: Filter α) : Prop :=
  ∀ᶠx in F, f x = g x

@[expose] public def atTop (α: Type*) [LE α] : Filter α :=
  ⨅i, 𝓟 (Set.Ici i)
@[expose] public def atBot (α: Type*) [LE α] : Filter α :=
  ⨅i, 𝓟 (Set.Iic i)

public theorem atTop_eq_pure (α: Type*) [LE α] [LT α] [Top α] [IsLawfulTop α] [IsPartialOrder α] : atTop α = pure ⊤ := by
  apply le_antisymm
  · apply sInf_le
    exists ⊤; dsimp
    rw [pure_eq_principal]; congr
    ext a; apply Iff.intro
    intro h; apply le_antisymm
    assumption; apply le_top
    intro rfl; apply le_refl
  · apply le_sInf
    rintro _ ⟨x, rfl⟩
    dsimp; refine le_principal_iff.mpr ?_
    rw [mem_pure_iff]
    apply le_top

public theorem atBot_eq_pure (α: Type*) [LE α] [LT α] [Bot α] [IsLawfulBot α] [IsPartialOrder α] : atBot α = pure ⊥ := by
  apply le_antisymm
  · apply sInf_le
    exists ⊥; dsimp
    rw [pure_eq_principal]; congr
    ext a; apply Iff.intro
    intro h; apply le_antisymm
    apply bot_le; assumption
    intro rfl; apply le_refl
  · apply le_sInf
    rintro _ ⟨x, rfl⟩
    dsimp; refine le_principal_iff.mpr ?_
    rw [mem_pure_iff]
    apply bot_le

end Filter
