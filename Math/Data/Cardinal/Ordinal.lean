module

public import Math.Data.Ordinal.Basic
public import Math.Data.Cardinal.Order
public import Math.Data.Cardinal.Semiring
public import Math.Order.Monotone
public import Math.Order.ConditionallyCompleteLattice.Defs
public import Math.Logic.Small

import Math.Order.WellOrdering
import Math.Data.Ordinal.Lattice
import Math.Data.Embedding.Basic
import Math.Data.Bijection.Basic

namespace Math

public def Ordinal.card : Ordinal -> Cardinal :=
  lift (fun {A} r => .type A) <| by
    intro A B r s _ _ h
    apply Cardinal.sound
    exact h.toEquiv

@[simp] public theorem Ordinal.type_card {r: α -> α -> Prop} [IsWellOrder r] : card (type r) = Cardinal.type α := by
  apply Ordinal.lift_type

public theorem Ordinal.card_mono : IsMonotone card := by
  intro a b h
  induction a with | @type α r =>
  induction b with | @type β s =>
  rw [Ordinal.type_card, Ordinal.type_card]
  have ⟨h⟩ := Ordinal.type_le_type.mp h
  apply Cardinal.type_le_type h

noncomputable section

namespace Cardinal

open Classical

theorem exists_ord_eq_card (c: Cardinal) : ∃o: Ordinal, o.card = c := by
  induction c with | _ α =>
  exists (Ordinal.type (well_order α))
  simp

public def ord (c: Cardinal) : Ordinal :=
  Relation.min (· < ·) c.exists_ord_eq_card
public theorem ord_spec (c: Cardinal) : c.ord.card = c :=
  Relation.min_spec (· < ·) c.exists_ord_eq_card
theorem of_lt_ord (c: Cardinal) : ∀o: Ordinal, o.card = c -> ¬o < c.ord :=
  Relation.not_lt_min (· < ·) c.exists_ord_eq_card

theorem type_ord (α: Type*) : ∃(r: α -> α -> Prop) (_wo: IsWellOrder r), (type α).ord = Ordinal.type r := by
  induction h:(type α).ord with | @type β r _ =>
  have := h ▸ (type α).ord_spec; simp at this
  replace := exact this
  obtain ⟨this⟩ := this
  let s := fun a b => r (this.symm a) (this.symm b)
  have eqv : r ≃r s := RelEquiv.symm {
    toEquiv := this.symm
    map_rel_iff := Iff.rfl
  }
  have emb : s ↪r r := {
    toFun := eqv.symm
    injective := inj eqv.symm
    map_rel_iff := map_rel_iff eqv.symm
  }
  have := emb.liftWellOrder

  refine ⟨s, this, ?_⟩
  apply Ordinal.sound
  assumption

@[simp] public theorem ord_card (c: Cardinal) : c.ord.card = c := by
  induction c with | _ α =>
  obtain ⟨r, wo, h⟩ := type_ord α
  rw [h]; simp

public theorem card_lt_of_lt_ord (c: Cardinal) : ∀o < c.ord, o.card < c := by
  intro o ho
  induction o with | @type α r _ =>
  induction c with | @type β =>
  have ⟨s, swo, eq⟩ :=type_ord β
  rw [eq] at ho
  replace ⟨ho⟩ := Ordinal.type_lt_type.mp ho
  simp; apply And.intro
  apply type_le_type
  exact Embedding.coe ho.toInitialSeg
  intro h; replace ⟨h⟩ := of_type_le_type h
  replace h := Equiv.antisymm (Embedding.coe ho.toInitialSeg) h
  apply of_lt_ord (type β) (Ordinal.type r) (by
    simp; apply sound
    assumption)
  rw [eq]; apply Ordinal.type_lt_type.mpr
  exact ⟨ho⟩

public theorem ord_lt_of_lt_card (c: Cardinal) : ∀o: Ordinal, c < o.card -> c.ord < o := by
  intro o ho; apply not_le.mp
  induction o with | @type α r _ =>
  induction c with | @type β =>
  have ⟨s, swo, eq⟩ :=type_ord β
  intro o_le_ord
  rw [eq] at o_le_ord
  replace ⟨o_le_ord⟩ := Ordinal.type_le_type.mp o_le_ord
  simp at ho
  have ⟨a_eqv_b⟩ := of_type_le_type (ho.left)
  replace a_eqv_b := Equiv.antisymm (Embedding.coe o_le_ord) a_eqv_b
  rw [sound a_eqv_b] at ho
  nomatch lt_irrefl ho

public theorem ord_strictMono : IsStrictMonotone ord := by
  intro a b h
  apply ord_lt_of_lt_card _ b.ord
  simpa

public theorem lt_of_ord_lt_ord {a b: Cardinal} : a.ord < b.ord -> a < b := by
  intro h
  simpa using card_lt_of_lt_ord _ _ h

public instance : IsLinearOrder Cardinal where
  connected a b := by
    rcases lt_connected a.ord b.ord with h | h | h
    · left; apply lt_of_ord_lt_ord; assumption
    · right; left
      simpa using congrArg Ordinal.card h
    · right; right; apply lt_of_ord_lt_ord; assumption

public def ordHom : Cardinal ↪o Ordinal where
  toFun := Cardinal.ord
  injective := Cardinal.ord_strictMono.inj
  map_rel_iff := Cardinal.ord_strictMono.le_iff_le.symm

public def ordLtHom : (· < ·: Cardinal -> Cardinal -> Prop) ↪r (· < ·: Ordinal ->  Ordinal -> Prop) where
  toFun := Cardinal.ord
  injective := Cardinal.ord_strictMono.inj
  map_rel_iff {a b} := by
    rw [lt_iff_le_and_not_ge, lt_iff_le_and_not_ge,
      Cardinal.ord_strictMono.le_iff_le, Cardinal.ord_strictMono.le_iff_le]

public instance : IsWelFounded (· < ·: Cardinal -> Cardinal -> Prop) :=
  ordLtHom.liftWellOrder.toIsWelFounded

public theorem lt_two_pow (c: Cardinal.{u}) : c < (2: ℕ) ^ c := by
  change c < (Cardinal.ulift (type (Fin 2)): Cardinal) ^ c
  induction c with | _ α =>
  simp; apply not_le.mp; intro h
  replace ⟨h⟩ := of_type_le_type h
  apply Embedding.no_embedding_from_powerset (α := α)
  apply Embedding.trans _ h
  let h': Bool ≃ (ULift.{u} (Fin 2)) := ?_
  apply Embedding.trans _ (Embedding.coe <| Equiv.congr_func (Equiv.id _) h')
  refine {
    toFun f a := f a
    injective {a b} h := by
      replace h := congrFun h
      simp at h; ext; apply h
  }
  exact {
    toFun
    | false => ⟨0⟩
    | true => ⟨1⟩
    invFun
    | ⟨0⟩ => false
    | ⟨1⟩ => true
    leftInv | ⟨0⟩ | ⟨1⟩ => rfl
    rightInv | false | true => rfl
  }

theorem exists_gt (c: Cardinal.{u}) : ∃c', c < c' := by
  exists (type (Fin 2): Cardinal) ^ c
  apply not_le.mp; intro h
  induction c with | _ α =>
  replace h : (type (Fin 2)) ^ type α ≤ type α := h
  rw [type_hpow_type] at h
  replace ⟨h⟩ := of_type_le_type h
  apply Embedding.no_embedding_from_powerset (α := α)
  apply Embedding.trans _ h
  let h': Bool ≃ (Fin 2) := ?_
  apply Embedding.trans _ (Embedding.coe <| Equiv.congr_func (Equiv.id _) h')
  refine {
    toFun f a := f a
    injective {a b} h := by
      replace h := congrFun h
      simp at h; ext; apply h
  }
  exact {
    toFun
    | false => 0
    | true => 1
    invFun
    | 0 => false
    | 1 => true
    leftInv | 0 | 1 => rfl
    rightInv | false | true => rfl
  }

def succ' (c: Cardinal) : Cardinal := Relation.min (· < ·) c.exists_gt
theorem lt_succ'_self (c: Cardinal) : c < c.succ' :=
  Relation.min_spec _ _
theorem of_lt_succ' (c: Cardinal) : ∀a < c.succ', a ≤ c := by
  intro a ha; apply not_lt.mp; intro h
  exact Relation.not_lt_min (· < ·) c.exists_gt a h ha

theorem succ'_strictMonotone : IsStrictMonotone succ' := by
  intro a b h; apply not_le.mp; intro h'
  replace h' := lt_or_eq_of_le h'
  rcases h' with h' | h'
  have := lt_of_lt_of_le (lt_trans h (lt_succ'_self _)) (of_lt_succ' _ _ h')
  nomatch lt_irrefl this
  have := of_lt_succ' a b
  rw [←h'] at this
  replace this := this (lt_succ'_self _)
  nomatch lt_of_lt_of_le h this

public def succ : Cardinal ↪o Cardinal where
  toFun := succ'
  injective := succ'_strictMonotone.inj
  map_rel_iff := succ'_strictMonotone.le_iff_le.symm

public theorem lt_succ_self (c: Cardinal) : c < c.succ := lt_succ'_self _
public theorem succ_strictMonotone : IsStrictMonotone succ := succ'_strictMonotone

public instance : WellFoundedRelation Cardinal where
  rel a b := a < b
  wf := wf

noncomputable section
open Classical.UniqueChoice

public instance : Bot Cardinal where
  bot := type PEmpty
public instance : IsLawfulBot Cardinal where
  bot_le a := by
    induction a; apply type_le_type
    exact ⟨⟨elim_empty⟩, rec_elim_empty⟩

public instance : Min Cardinal := minOfLe
public instance : Max Cardinal := maxOfLe

public instance : InfSet Cardinal where
  sInf U :=
    if hU:U.Nonempty then
      Relation.min (· < ·) ((Set.nonempty_spec _).mp hU)
    else
      ⊥

public instance : SupSet Cardinal where
  sSup U := ⨅ U.upperBounds

public instance : IsLawfulInf Cardinal where
  sInf_le U := by
    intro o hu
    change (if _:_ then _ else _) ≤ _
    have : U.Nonempty := ⟨_, hu⟩
    rw [dite_eq_left this]; apply not_lt.mp
    intro h; exact Relation.not_lt_min (α := Cardinal) (· < ·)
      (Set.nonempty_spec _ |>.mp this) _ hu h

theorem min_eq (a b: Cardinal) : a ⊓ b = if a ≤ b then a else b := rfl
theorem max_eq (a b: Cardinal) : a ⊔ b = if a ≤ b then b else a := rfl

instance : IsLattice Cardinal where
  left_le_max {a b} := by
    rw [max_eq]; split
    assumption; rfl
  right_le_max {a b} := by
    rw [max_eq]; split
    rfl; apply le_of_lt
    apply not_le.mp; assumption
  max_le {x a b} ha hb := by
    rw [max_eq]; split <;> assumption
  min_le_left {a b} := by
    rw [min_eq]; split
    rfl; apply le_of_lt
    apply not_le.mp; assumption
  min_le_right {a b} := by
    rw [min_eq]; split
    assumption; rfl
  le_min {x a b} ha hb := by
    rw [min_eq]; split <;> assumption

instance : IsConditionalInfLattice Cardinal where
  csInf_le U _ := sInf_le U
  le_csInf U hU := by
    change (if _:_ then _ else _) ∈ _
    rw [dite_eq_left hU]
    intro x hx; apply hx
    exact Relation.min_spec (α := Cardinal) (· < ·)
      (Set.nonempty_spec _ |>.mp hU)

public instance : IsConditionallyCompleteLattice Cardinal where
  le_csSup U hU x hx := by
    apply le_csInf
    assumption
    intro y hy; apply hy
    assumption
  csSup_le U hU x hx := by
    apply csInf_le
    · exists ⊥; intro x hx
      apply bot_le
    · assumption

end

public theorem lt_ord_of_card_lt {c: Cardinal} {o: Ordinal} : o.card < c -> o < c.ord := by
  intro h
  rw [←not_le] at *; intro g; apply h; clear h
  simpa using Ordinal.card_mono _ _ g

theorem boundedAbove_range {ι: Type u} (f: ι -> Cardinal.{u}) : Set.boundedAbove (Set.range f) := by
  obtain ⟨α, rfl⟩ : ∃f': ι -> Type u, f = Cardinal.type ∘ f' := ⟨(fun c: Cardinal => c.exists_rep.choose) ∘ f, by
    ext i; simp; symm
    apply Classical.choose_spec (f i).exists_rep⟩
  exists type (Σi, α i)
  rintro _ ⟨x, rfl⟩
  dsimp; apply type_le_type
  exact {
    toFun := Sigma.mk _
    injective {a b} h := by
      cases h; rfl
  }

public instance (a: Cardinal.{u}) : Small.{u} (Set.Iic a) := by
  obtain ⟨α, rfl⟩ := a.exists_rep
  apply Small.of_surj (α := Set α)
  refine { toFun s := ?_, surjective := ?_ }
  exact {
    val := type s
    property := by
      apply Cardinal.type_le_type
      exact Embedding.subtype_val
  }
  intro ⟨x, hx⟩
  induction x with | _ β =>
  replace ⟨hx⟩ := Cardinal.of_type_le_type hx
  exists Set.range hx
  dsimp; congr 1; symm; apply sound
  apply Equiv.ofBij
  apply Bijection.range hx

public instance (a: Cardinal.{u}) : Small.{u} (Set.Iio a) := by
  apply Small.of_embed (β := Set.Iic a)
  apply Embedding.congr_subtype
  intro x hx
  apply le_of_lt (α := Cardinal)
  assumption

end Cardinal

namespace Ordinal

theorem boundedAbove_range {ι: Type u} (f: ι -> Ordinal.{u}) : Set.boundedAbove (Set.range f) := by
  classical
  exists (⨆ i, (f i).card.succ).ord
  rintro a ⟨i, rfl⟩
  apply le_of_lt
  apply Cardinal.lt_ord_of_card_lt
  apply lt_of_lt_of_le
  apply Cardinal.lt_succ_self
  apply  le_csSup
  · apply Cardinal.boundedAbove_range
  · apply Set.mem_range'

public theorem boundedAbove_of_small (U: Set Ordinal.{u}) [Small.{u} U] : U.boundedAbove := by
  obtain ⟨β, ⟨eqv⟩⟩ := Small.exists_equiv U
  have ⟨bound, hbound⟩ := boundedAbove_range fun x => (eqv.symm x).val
  exists bound; intro u hu
  apply hbound
  simp; exists eqv ⟨u, hu⟩
  simp

public instance (a: Ordinal.{u}) : Small.{u} (Set.Iio a) := by
  induction a with | @type α r =>
  apply Small.of_surj (α := α)
  refine { toFun a := ?_, surjective := ?_ }
  exact {
    val := rank r a
    property := Ordinal.rank_lt_type _ _
  }
  intro ⟨x, hx⟩
  obtain ⟨x, rfl⟩ := (lt_type_iff r _).mp hx
  exists x

public instance [LEM] (a: Ordinal.{u}) : Small.{u} (Set.Iic a) := by
  apply Small.of_embed (β := Set.Iio (a + 1))
  refine Embedding.congr_subtype ?_
  rintro x hx
  apply lt_of_le_of_lt (α := Ordinal) hx
  exact lt_succ_self a

@[expose] public protected def IsInitial (o: Ordinal) : Prop := o.card.ord = o

@[expose] public protected def initialOrdinals : Set Ordinal := Set.mk Ordinal.IsInitial

end Ordinal

public noncomputable def Cardinal.equiv_initial_ordinals : Cardinal ≃o { o // Ordinal.IsInitial o } where
  toFun c := {
    val := c.ord
    property := by simp [Ordinal.IsInitial]
  }
  invFun o := o.val.card
  leftInv c := by ext; simp; rw [c.property]
  rightInv c := by simp
  map_rel_iff {a b} := by
    change a ≤ b ↔ a.ord ≤ b.ord
    apply Iff.intro
    intro h
    · classical
      rcases lt_or_eq_of_le h with h | h
      · apply le_of_lt
        refine ord_lt_of_lt_card a b.ord ?_
        rwa [Cardinal.ord_card]
      · subst b; apply le_refl
    · intro h
      rw [←Cardinal.ord_card a, ←Cardinal.ord_card b]
      apply Ordinal.card_mono; assumption
