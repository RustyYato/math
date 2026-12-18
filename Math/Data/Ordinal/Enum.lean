module

public import Math.Data.Ordinal.Basic
public import Math.Data.Cardinal.Order
public import Math.Logic.Small
public import Math.Order.Set
public import Math.Order.Monotone
public import Math.Data.Cardinal.Ordinal
public import Math.Data.Cardinal.Semiring

import Math.Data.Ordinal.Lattice
import Math.Data.Ordinal.Lattice

namespace Math

namespace Ordinal

public instance (s: Set α) (f: α -> β) [Small.{u} s] : Small.{u} (s.image f) := by
  apply Small.of_surj (α := s)
  refine { toFun x := { val := f x, property := ?_ }, surjective := ?_ }
  apply Set.mem_image'; exact x.property
  rintro ⟨_, a, a_in_s, rfl⟩
  exists ⟨a, a_in_s⟩

open Classical

public noncomputable def enumOrd (U: Set Ordinal.{u}) (o: Ordinal.{u}) : Ordinal.{u} :=
  ⨅ (U ∩ Set.mk fun x => ∀(o': Ordinal), o' < o -> enumOrd U o' < x)
termination_by o

public theorem enumOrd_le_of_forall_lt (ha : a ∈ s) (H : ∀ b < o, enumOrd s b < a) : enumOrd s o ≤ a := by
  rw [enumOrd]
  apply sInf_le
  exact ⟨ha, H⟩

public theorem enumOrd_nonempty.{u} {U: Set Ordinal.{u}} (hU: ¬U.boundedAbove) (x: Ordinal.{u}) :
  (U ∩ Set.mk fun y => ∀(o': Ordinal), o' < x -> enumOrd U o' < y).Nonempty := by
  rw [Set.not_bddAbove_iff] at hU
  have ⟨a, ha⟩ := boundedAbove_of_small <| (Set.Iio x).image (enumOrd U)
  obtain ⟨b, hb, hba⟩ := hU a
  refine ⟨b, hb, fun c hc ↦ lt_of_le_of_lt ?_ hba⟩
  apply ha
  apply Set.mem_image'
  assumption

private theorem enumOrd_mem_aux (hs : ¬s.boundedAbove) (o : Ordinal) :
    enumOrd s o ∈ s ∩ Set.mk fun b => ∀ c, c < o → enumOrd s c < b := by
  rw [enumOrd]
  exact csInf_mem (enumOrd_nonempty hs o)

variable {s: Set Ordinal}

public theorem enumOrd_mem (hs : ¬s.boundedAbove) (o : Ordinal) : enumOrd s o ∈ s :=
  (enumOrd_mem_aux hs o).1

public theorem enumOrd_strictMono (hs : ¬s.boundedAbove) : IsStrictMonotone (enumOrd s) :=
  fun a b ↦ (enumOrd_mem_aux hs b).2 a

public theorem enumOrd_injective (hs : ¬s.boundedAbove) : Function.Injective (enumOrd s) :=
  (enumOrd_strictMono hs).inj

public theorem enumOrd_inj (hs : ¬s.boundedAbove) {a b : Ordinal} : enumOrd s a = enumOrd s b ↔ a = b :=
  (enumOrd_injective hs).eq_iff

public theorem enumOrd_le_enumOrd (hs : ¬s.boundedAbove) {a b : Ordinal} :
    enumOrd s a ≤ enumOrd s b ↔ a ≤ b :=
  (enumOrd_strictMono hs).le_iff_le

public theorem enumOrd_lt_enumOrd (hs : ¬s.boundedAbove) {a b : Ordinal} :
    enumOrd s a < enumOrd s b ↔ a < b :=
  (enumOrd_strictMono hs).lt_iff_lt

public theorem le_enumOrd_self (hs : ¬s.boundedAbove) (o: Ordinal) : o ≤ enumOrd s o := by
  induction o using wf_induction (α := Ordinal) (· < ·) with
  | _ o ih =>
  apply not_lt.mp
  intro h
  have := not_lt.mpr ((enumOrd_strictMono hs).le_iff_le.mp (ih _ h))
  contradiction

public theorem range_enumOrd (hs : ¬s.boundedAbove) : Set.range (enumOrd s) = s := by
  ext o
  let t := Set.mk fun x => o ≤ enumOrd s x
  apply Iff.intro
  · rintro ⟨b, rfl⟩
    exact enumOrd_mem hs b
  · intro ha
    refine ⟨(⨅ t), ?_⟩
    apply le_antisymm (enumOrd_le_of_forall_lt ha ?_) ?_
    · intro b hb
      apply not_le.mp
      intro hb'
      exact not_le.mpr hb (sInf_le _ _ hb')
    · apply csInf_mem (U := t)
      exists o
      apply le_enumOrd_self
      assumption

public theorem enumOrd_surj (hs : ¬s.boundedAbove) (hx: x ∈ s) : x ∈ Set.range (enumOrd s) := by
  rwa [range_enumOrd hs]

public protected theorem initialOrdinals_unboundedAbove : ¬Ordinal.initialOrdinals.boundedAbove := by
  intro ⟨o, ho⟩
  refine not_lt.mpr (ho ((2: ℕ) ^ o.card: Cardinal).ord ?_) ?_
  · change Ordinal.IsInitial _; unfold Ordinal.IsInitial
    simp
  · refine Cardinal.lt_ord_of_card_lt ?_
    exact Cardinal.lt_two_pow o.card

public noncomputable def initialOrdinal : Ordinal ≃o { o: Ordinal // o.IsInitial } where
  toEquiv := Equiv.ofBij {
    toFun o := {
      val := enumOrd (Set.mk fun o => o.IsInitial) o
      property := enumOrd_mem Ordinal.initialOrdinals_unboundedAbove _
    }
    injective {a b} h := enumOrd_injective Ordinal.initialOrdinals_unboundedAbove (Subtype.mk.inj h)
    surjective a := by
      have ⟨x, hx⟩ := enumOrd_surj Ordinal.initialOrdinals_unboundedAbove a.property
      exists x; dsimp; ext; assumption
  }
  map_rel_iff {a b} := by
    change _ ↔ enumOrd Ordinal.initialOrdinals a ≤ enumOrd Ordinal.initialOrdinals b
    symm; apply enumOrd_le_enumOrd
    exact Ordinal.initialOrdinals_unboundedAbove

end Ordinal

public noncomputable def Cardinal.enum : Ordinal.{u} ≃o Cardinal.{u} :=
  Ordinal.initialOrdinal.trans Cardinal.equiv_initial_ordinals.symm

-- the statement of the continuum hypothesis
open Ordinal in
example : Prop := Cardinal.enum (ω + 1) = Cardinal.type (ℕ -> Prop)
