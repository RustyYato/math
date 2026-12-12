module

public import Math.Order.CompleteLattice.Defs
public import Math.Order.GaloisConnection

namespace Math.Order

public structure Filter (α: Type*) [LE α] [Min α] where
  toSet: Set α
  mem_min {a b: α} : a ∈ toSet -> b ∈ toSet -> a ⊓ b ∈ toSet
  mem_ge {a b: α} : a ∈ toSet -> a ≤ b -> b ∈ toSet

namespace Filter

variable [LE α] [Min α]

public instance : SetLike (Filter α) α where

public instance : LE (Filter α) where
  le a b := b ⊆ a
public instance : LT (Filter α) where
  lt a b := a ≤ b ∧ ¬b ≤ a

public instance : IsPartialOrder (Filter α) where
  lt_iff_le_and_not_ge := Iff.rfl
  refl _ := Set.sub_refl _
  htrans := flip Set.sub_trans
  antisymm {_ _} h g := Set.coe_inj (Set.sub_antisymm g h)

@[ext] public theorem ext {a b: Filter α} (h: ∀x, x ∈ a ↔ x ∈ b) : a = b := SetLike.ext _ _ h

inductive Generate [Min α] [LE α] (U: Set α) : α -> Prop where
| of (x: α) (hx: x ∈ U) : Generate U x
| min {a b: α} : Generate U a -> Generate U b -> Generate U (a ⊓ b)
| ge {a b: α} : Generate U a -> a ≤ b -> Generate U b

public def generate (U: Set α) : Filter α where
  toSet := { Mem := Generate U }
  mem_min := Generate.min
  mem_ge := Generate.ge

public theorem generate_of (U: Set α) : U ⊆ generate U := Generate.of
public theorem of_generate (U: Set α) (f: Filter α) (hf: U ⊆ f) : generate U ⊆ f := by
  intro x hx; induction hx with
  | of => apply hf; assumption
  | min => apply mem_min <;> assumption
  | ge => apply mem_ge <;> assumption

@[expose] public def gi (α: Type*) [Min α] [LE α] : GaloisInsertion (α := Set α) (β := (Filter α)ᵒᵖ) (OrderOpp.mk ∘ generate) (toSet ∘ OrderOpp.get) where
  gc a b := by
    dsimp; apply Iff.intro
    · intro h x hx; apply h
      apply generate_of
      assumption
    · intro h x hx;
      apply of_generate
      assumption
      assumption
  le_l_u := by
    intro f x hx
    dsimp; apply generate_of
    assumption
  choice U hU := {
    toSet := U
    mem_min {a b} ha hb := by apply hU; apply mem_min <;> (apply generate_of; assumption)
    mem_ge {a b} ha hb := by apply hU; apply mem_ge; apply generate_of; assumption; assumption
  }
  choice_eq U hU := by
    apply congrArg OrderOpp.mk; ext x
    apply Iff.intro; apply generate_of
    apply of_generate; rfl

public instance : GaloisConnection.CompleteLattice (Filter α) := {
  (gi α).instCompleteLattice.dual with
  top := {
    toSet := ⊥
    mem_min := nofun
    mem_ge := nofun
  }
  le_top := nofun
}

@[expose] public def copy (f: Filter α) (U: Set α) (h: ∀x, x ∈ f ↔ x ∈ U) : Filter α where
  toSet := U
  mem_min {a b} ha hb := by apply (h _).mp; apply mem_min <;> (apply (h _).mpr; assumption)
  mem_ge {a b} ha hb := by apply (h _).mp; apply mem_ge; apply (h _).mpr; assumption; assumption

@[expose] public def IsProper (a: Filter α) : Prop := a.toSet.Nonempty

public theorem IsProper.lt_top {a: Filter α} (ha: a.IsProper) : a < ⊤ := by
  apply And.intro; apply le_top
  intro hx; obtain ⟨a, ha⟩ := ha
  exact hx a ha

section Principal

variable [LT α] [IsInfSemilattice α]

@[expose] public def principal : α →o Filter α where
  toFun a := {
    toSet := Set.Ici a
    mem_min {_ _} hx hy := id (α := a ≤ _) (le_min hx hy)
    mem_ge {_} {_} hx hy := le_trans hx hy
  }
  map_rel_iff {a b} := by
    apply Iff.intro
    intro h x hx
    exact le_trans h hx
    intro h; apply h; exact le_refl _

scoped notation "𝓟" => Filter.principal

@[simp] public theorem mem_principal {s t : α} : s ∈ 𝓟 t ↔ t ≤ s := Iff.rfl

public theorem IsProper.principal (a: α) : (𝓟 a).IsProper := by exists a; exact le_refl _

public theorem mem_principal_self {a: α} : a ∈ 𝓟 a := by
  apply mem_principal.mpr; rfl

public theorem le_principal_iff {s: α} : f ≤ 𝓟 s ↔ s ∈ f := by
  apply Iff.intro
  intro h
  apply h
  apply mem_principal_self
  intro h x hx
  have := mem_principal.mp hx
  apply mem_ge
  assumption
  assumption

end Principal

end Filter
