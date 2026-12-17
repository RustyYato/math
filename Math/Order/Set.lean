module

public import Math.Data.Set.Defs
public import Math.Order.Defs
public import Math.Data.Set.Nonempty
import Math.Tactic.Basic

@[expose] section
namespace Math

public class SupSet (α: Type*) where
  sSup : Set α -> α
public class InfSet (α: Type*) where
  sInf : Set α -> α

prefix:100 "⨆ " => SupSet.sSup
prefix:100 "⨅ " => InfSet.sInf

namespace Set

public instance : SupSet (Set α) where
  sSup U := ⋃ U

public instance : InfSet (Set α) where
  sInf U := ⋂ U

@[simp] public theorem sSup_eq_sUnion (s: Set (Set α)) : ⨆ s = ⋃ s := rfl
@[simp] public theorem sInf_eq_sInter (s: Set (Set α)) : ⨅ s = ⋂ s := rfl

public def iSup [SupSet α] (s: ι -> α) : α := ⨆ (Set.range s)
public def iInf [InfSet α] (s: ι -> α) : α := ⨅ (Set.range s)

section Syntax

open Lean Meta PrettyPrinter TSyntax.Compat

macro (name := big_op_iSup) "⨆ " xs:explicitBinders ", " b:term:60 : term => expandExplicitBinders ``iSup xs b
macro (name := big_op_iInf) "⨅ " xs:explicitBinders ", " b:term:60 : term => expandExplicitBinders ``iInf xs b

@[app_unexpander iSup] public meta def unexpand_iSup : Unexpander
  | `($(_) fun $x:ident => ⨆ $xs:binderIdent*, $b) => `(⨆ $x:ident $xs:binderIdent*, $b)
  | `($(_) fun $x:ident => $b)                     => `(⨆ $x:ident, $b)
  | `($(_) fun ($x:ident : $t) => $b)              => `(⨆ ($x:ident : $t), $b)
  | _                                              => throw ()

@[app_unexpander iInf] public meta def unexpand_iInf : Unexpander
  | `($(_) fun $x:ident => ⨅ $xs:binderIdent*, $b) => `(⨅ $x:ident $xs:binderIdent*, $b)
  | `($(_) fun $x:ident => $b)                     => `(⨅ $x:ident, $b)
  | `($(_) fun ($x:ident : $t) => $b)              => `(⨅ ($x:ident : $t), $b)
  | _                                              => throw ()

end Syntax

@[simp] public theorem mem_iSup (f: ι -> Set α) : x ∈ ⨆i, f i ↔ ∃i, x ∈ f i := by
  simp [iSup]
  apply Iff.intro
  intro ⟨_, ⟨i, rfl⟩, _⟩
  exists i
  intro ⟨i, hi⟩
  exists f i
  apply And.intro _ hi
  exists i

@[simp] public theorem mem_iInf (f: ι -> Set α) : x ∈ ⨅i, f i ↔ ∀i, x ∈ f i := by
  simp [iInf]

public theorem iSup_inter (f: ι -> Set α) (b: Set α) : (⨆i, f i) ∩ b = ⨆i, f i ∩ b := by
  ext i; simp

section

variable [LEM] (U: Set α) (r: α -> α -> Prop) [IsWelFounded r] [IsConnected r (· = ·)] (h: ∃x, x ∈ U)

public theorem exists_unique_min (h: ∃x, x ∈ U) : exists_unique fun x => x ∈ U ∧ ∀y ∈ U, ¬r y x := by
  obtain ⟨x, hx⟩ := h
  induction x using (wf (R := r)).induction with
  | _ x ih =>
  rcases em (∃y ∈ U, r y x) with h | h
  obtain ⟨y, mem, hy⟩ := h
  apply ih; assumption; assumption
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  assumption
  intro y mem hy
  exact h ⟨y, mem, hy⟩
  intro b hb
  obtain ⟨mem, hb⟩ := hb
  rcases connected (R := r) x b with hx | hx | hx
  · exfalso; apply hb _ _ hx
    assumption
  · assumption
  · exfalso; apply h; exists b
public noncomputable def unique_min : α := Classical.unique_choose (exists_unique_min U r h)
public theorem unique_min_mem : unique_min U r h ∈ U := (Classical.unique_choose_spec (exists_unique_min U r h)).left
public theorem not_lt_unique_min : ∀x ∈ U, ¬r x (unique_min U r h) := (Classical.unique_choose_spec (exists_unique_min U r h)).right

end

variable [LE α]

public def upperBounds (U: Set α) : Set α where
  Mem a := ∀u ∈ U, u ≤ a
public def lowerBounds (U: Set α) : Set α where
  Mem a := ∀u ∈ U, a ≤ u

@[simp] public theorem mem_upperBounds (U: Set α) : ∀{x}, x ∈ U.upperBounds ↔ ∀u ∈ U, u ≤ x := Iff.rfl
@[simp] public theorem mem_lowerBounds (U: Set α) : ∀{x}, x ∈ U.lowerBounds ↔ ∀u ∈ U, x ≤ u := Iff.rfl

public def boundedAbove (U: Set α) := (upperBounds U).Nonempty
public def boundedBelow (U: Set α) := (lowerBounds U).Nonempty

public def isMax (a: α) (U: Set α) := a ∈ U ∩ U.upperBounds
public def isMin (a: α) (U: Set α) := a ∈ U ∩ U.lowerBounds

public def isGLB (a: α) (U: Set α) := U.lowerBounds.isMax a
public def isLUB (a: α) (U: Set α) := U.upperBounds.isMin a

public theorem isLUB_unique [LT α] [IsPartialOrder α] (a b: α) (U: Set α) (ha: U.isLUB a) (hb: U.isLUB b) : a = b := by
  apply le_antisymm
  apply ha.right
  apply hb.left
  apply hb.right
  apply ha.left
public theorem isGLB_unique [LT α] [IsPartialOrder α] (a b: α) (U: Set α) (ha: U.isGLB a) (hb: U.isGLB b) : a = b :=
  isLUB_unique (α := αᵒᵖ) a b U ha hb

section

variable [LT α]

public def Iio (a: α) : Set α where
  Mem x := x < a
public def Ioi (a: α) : Set α where
  Mem x := a < x
public def Iic (a: α) : Set α where
  Mem x := x ≤ a
public def Ici (a: α) : Set α where
  Mem x := a ≤ x
public def Ioo (a b: α) : Set α := Ioi a ∩ Iio b
public def Ioc (a b: α) : Set α := Ioi a ∩ Iic b
public def Ico (a b: α) : Set α := Ici a ∩ Iio b
public def Icc (a b: α) : Set α := Ici a ∩ Iic b

end

public def IsInterval (s: Set α) : Prop := ∀a b, a ∈ s -> b ∈ s -> ∀x, a ≤ x -> x ≤ b -> x ∈ s

public theorem IsInterval.top : IsInterval (⊤: Set α) := by intros _ _ _ _ _ _ _; trivial
public theorem IsInterval.bot : IsInterval (⊥: Set α) := nofun

public theorem IsInterval.inter {s t: Set α} (hs: Set.IsInterval s) (ht: Set.IsInterval t) : IsInterval (s ∩ t) := by
  intro x y ⟨_, _⟩ ⟨_, _⟩ z xz zy
  apply And.intro
  apply hs x y _ _ z <;> assumption
  apply ht x y _ _ z <;> assumption

variable [LT α] [IsPreorder α]

public theorem IsInterval.Iic (a: α) : IsInterval (Set.Iic a) := by
  intro x y hx hy z xz zy
  apply le_trans zy
  assumption
public theorem IsInterval.Ici (a: α) : IsInterval (Set.Ici a) := by
  intro x y hx hy z xz zy
  apply le_trans _ xz
  assumption
public theorem IsInterval.Iio (a: α) : IsInterval (Set.Iio a) := by
  intro x y hx hy z xz zy
  apply lt_of_le_of_lt zy
  assumption
public theorem IsInterval.Ioi (a: α) : IsInterval (Set.Ioi a) := by
  intro x y hx hy z xz zy
  apply lt_of_lt_of_le _ xz
  assumption
public theorem IsInterval.Icc (a b: α) : IsInterval (Set.Icc a b) := inter (Ici _) (Iic _)
public theorem IsInterval.Ico (a b: α) : IsInterval (Set.Ico a b) := inter (Ici _) (Iio _)
public theorem IsInterval.Ioc (a b: α) : IsInterval (Set.Ioc a b) := inter (Ioi _) (Iic _)
public theorem IsInterval.Ioo (a b: α) : IsInterval (Set.Ioo a b) := inter (Ioi _) (Iio _)

omit [IsPreorder α] in
public theorem not_bddAbove_iff [LEM] [IsLinearOrder α] {s: Set α} : ¬s.boundedAbove ↔ ∀x, ∃a ∈ s, x < a := by
  simp only [boundedAbove, upperBounds, not_nonempty, eq_empty_iff, Set.mk_mem, LEM.not_forall]
  apply Iff.intro
  · intro h x
    have ⟨a, ha, h⟩ := h x
    have := not_le.mp h
    exists a
  · intro h x
    have ⟨a, ha, h⟩ := h x
    have := not_le.mpr h
    exists a
    exists ha

end Set

public class IsLawfulSup (α: Type*) [LE α] [SupSet α] where
  le_sSup (U: Set α) : ⨆ U ∈ U.upperBounds

public class IsLawfulInf (α: Type*) [LE α]  [InfSet α] where
  sInf_le (U: Set α) : ⨅ U ∈ U.lowerBounds

export IsLawfulSup (le_sSup)
export IsLawfulInf (sInf_le)

attribute [local irreducible] OrderOpp in
public instance [InfSet α] : SupSet αᵒᵖ where
  sSup U := .mk (⨅ (U.preimage .mk))
attribute [local irreducible] OrderOpp in
public instance [SupSet α] : InfSet αᵒᵖ where
  sInf U := .mk (⨆ (U.preimage .mk))
public instance [InfSet α] [LE α] [IsLawfulInf α] : IsLawfulSup αᵒᵖ where
  le_sSup := sInf_le (α := α)
public instance [SupSet α] [LE α] [IsLawfulSup α] : IsLawfulInf αᵒᵖ where
  sInf_le := le_sSup (α := α)

public instance : LE (Set α) where
  le := (· ⊆ ·)
public instance : LT (Set α) where
  lt a b := a ≤ b ∧ ¬b ≤ a

public instance : Max (Set α) where
  max a b := a ∪ b
public instance : Min (Set α) where
  min a b := a ∩ b

public instance : IsLattice (Set α) where
  lt_iff_le_and_not_ge := Iff.rfl
  refl := Set.sub_refl
  htrans := Set.sub_trans
  antisymm _ _ := Set.sub_antisymm
  left_le_max a b x hx := by left; assumption
  right_le_max a b x hx := by right; assumption
  min_le_left a b _ := And.left
  min_le_right a b _ := And.right
  max_le ha hb := by
    intro x h; cases h
    apply ha; assumption
    apply hb; assumption
  le_min ha hb := by
    intro x hx
    apply And.intro
    apply ha; assumption
    apply hb; assumption

public instance : IsLawfulSup (Set α) where
  le_sSup U u hu := by
    intro x hx; apply Set.mem_sUnion.mpr
    exists u

public instance : IsLawfulInf (Set α) where
  sInf_le U u hu := by
    intro x hx;
    replace hx := Set.mem_sInter.mp hx
    apply hx; assumption

public instance : IsLawfulTop (Set α) where
  le_top _ _ _ := True.intro
public instance : IsLawfulBot (Set α) where
  bot_le := nofun

public def Set.Induced (r: α -> α -> Prop) (U: Set α) :
  U -> U -> Prop := fun a b => r a b

namespace Set.Induced

variable (U: Set α) (r: α -> α -> Prop)

public instance [IsRefl r] : IsRefl (U.Induced r) where
  refl _ := refl (r := r) _
public instance [IsTrans r] : IsTrans (U.Induced r) where
  htrans := htrans (r := r)
public instance [IsConnected r (· = ·)] : IsConnected (U.Induced r) (· = ·) where
  connected a b := by
    rcases connected (R := r) a.val b.val with h | h | h
    left; assumption
    right; left; ext; assumption
    right; right; assumption
