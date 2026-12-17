module

public import Math.Data.Ordinal.Basic
public import Math.Data.Cardinal.Order
public import Math.Order.Monotone

import Math.Order.WellOrdering
import Math.Data.Cardinal.Semiring

namespace Math

public def Ordinal.card : Ordinal -> Cardinal :=
  lift (fun {A} r => .type A) <| by
    intro A B r s _ _ h
    apply Cardinal.sound
    exact h.toEquiv

@[simp] public theorem Ordinal.type_card {r: α -> α -> Prop} [IsWellOrder r] : card (type r) = Cardinal.type α := by
  apply Ordinal.lift_type

noncomputable section

open Classical

namespace Cardinal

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

theorem exists_gt (c: Cardinal) : ∃c', c < c' := by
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

public theorem succ_strictMonotone : IsStrictMonotone succ :=
  succ'_strictMonotone

public instance : WellFoundedRelation Cardinal where
  rel a b := a < b
  wf := wf
