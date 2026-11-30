module

public import Math.Data.Finite.Defs

namespace Math

theorem choose_on
  {α: Fin n -> Sort*}
  (f: ∀i, Nonempty (α i)) :
  Nonempty (∀i, α i) := by
  induction n with
  | zero => exact ⟨nofun⟩
  | succ n ih =>
    obtain ⟨a⟩ := f ⟨0, Nat.zero_lt_succ _⟩
    obtain ⟨g⟩ := ih (fun i => f i.succ)
    exact ⟨fun
      | ⟨0, _⟩ => a
      | ⟨i + 1, h⟩ => g ⟨i, Nat.lt_of_succ_lt_succ h⟩⟩

public theorem Finite.choose [DecidableEq ι] {α: ι -> Sort*} [ft: Finite ι]
  (f: ∀i, Nonempty (α i)) : Nonempty (∀i, α i) := by
  induction ft with | _ card bij =>
  have eqv := FiniteEncoder.toEquiv (.noInv bij)
  have ⟨f⟩ := choose_on (fun i => f (eqv.toFun i))
  refine ⟨fun i => cast ?_ (f (eqv.invFun i))⟩
  congr; apply eqv.leftInv

public theorem Finite.choice [DecidableEq ι] {α: ι -> Sort*} [Finite ι]
  {P: ∀i, α i -> Prop} (h: ∀i, ∃a: α i, P i a) : ∃f: ∀i, α i, ∀i, P i (f i) := by
  have ⟨f⟩ := Finite.choose (α := fun i => Σ'a: α i, P i a) ?_
  exists fun i => (f i).fst
  exact fun i => (f i).snd
  intro i
  have ⟨a, ha⟩ := h i
  exists a

def choose_squash_on {α: Fin n -> Sort*} (f: ∀i, Squash (α i)) : Squash (∀i, α i) :=
  match n with
  | 0 => Squash.mk nofun
  | _ + 1 =>
    (f 0).recOnSubsingleton fun a =>
    (choose_squash_on (fun i => f i.succ)).recOnSubsingleton fun g =>
    Squash.mk fun
      | ⟨0, _⟩ => a
      | ⟨i + 1, h⟩ => g ⟨i, Nat.lt_of_succ_lt_succ h⟩

public def choose_squash {α: ι -> Sort*} [DecidableEq ι] [ft: Fintype ι]
  (f: ∀i, Squash (α i)) : Squash (∀i, α i) :=
  (ft.toEquiv ι).recOnSubsingleton fun eqv =>
  (choose_squash_on (fun i: Fin (Fintype.card ι) => f (eqv i))).recOnSubsingleton fun f =>
  Squash.mk fun i => cast (by simp) (f (eqv.symm i))
