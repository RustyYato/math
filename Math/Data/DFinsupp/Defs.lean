module

public import Math.Data.Finset.Defs
public import Math.Logic.Funlike
import Math.Tactic.Basic

import Math.Data.Finset.Basic

namespace Math

public structure DFinsupp {ι: Type*} (α: ι -> Type*) [∀i, Zero (α i)] where
  toFun : ∀i, α i
  support: Squash {
    support : Multiset ι // ∀i ∉ support, toFun i = 0
  }

namespace DFinsupp

variable {I: Type*} {α: I -> Type*} [∀i, Zero (α i)] [DecidableEq I]
  {i j: I} {a: α i} {f: DFinsupp α}

public instance : DFunlike (DFinsupp α) I α where
  coeInj := by
    intro a b h; cases a; cases b; congr
    apply Subsingleton.helim
    cases h; rfl

omit [DecidableEq I] in
@[ext] public theorem ext (a b: DFinsupp α) (h: ∀i, a i = b i) : a = b := DFunlike.ext _ _ h

public instance  : Zero (DFinsupp α) where
  zero := {
    toFun _ := 0
    support := Squash.mk ⟨.nil, fun _ _ => rfl⟩
  }

@[expose] public def erase (i: I) (f: DFinsupp α) : DFinsupp α where
  toFun j := if i = j then 0 else f j
  support := f.support.lift fun | ⟨supp, hsupp⟩ => Squash.mk {
    val := supp
    property := by
      intro j hj; split; rfl
      apply hsupp; assumption
  }

@[simp] public theorem apply_erase_eq : erase i f i = 0 := by
  unfold erase; show (if _ then _ else _) = _; rw [ite_eq_left rfl]

public theorem apply_erase_ne (h: i ≠ j) : erase i f j = f j := by
  unfold erase; show (if _:_ then _ else _) = _; rw [dite_eq_right h]

@[expose] public def insert (i: I) (a: α i) (f: DFinsupp α) : DFinsupp α where
  toFun j := if h: i = j then cast (congrArg α h) a else f j
  support := f.support.lift fun | ⟨supp, hsupp⟩ => Squash.mk {
    val := i::ₘsupp
    property := by
      intro j hj; simp at hj; split
      subst j; nomatch hj.left rfl
      apply hsupp; exact hj.right
  }

@[simp] public theorem apply_insert_eq : insert i a f i = a := by
  unfold insert; show (if _ then _ else _) = _; rw [ite_eq_left rfl]

public theorem apply_insert_ne (h: i ≠ j) : insert i a f j = f j := by
  unfold insert; show (if _:_ then _ else _) = _; rw [dite_eq_right h]

@[expose] public def ι (i: I) (a: α i) : DFinsupp α := insert i a 0

@[simp] public theorem apply_ι_eq : ι i a i = a := apply_insert_eq

public theorem apply_ι_ne (h: i ≠ j) : ι i a j = 0 := apply_insert_ne h

public theorem ι_eq_insert_zero : ι i a = insert i a 0 := rfl
@[simp] public theorem erase_insert_eq : erase i (insert i a f) = erase i f := by
  ext j; by_cases h:i = j
  subst j; simp
  rw [apply_erase_ne h, apply_erase_ne h, apply_insert_ne h]
@[simp] public theorem insert_erase_eq : insert i a (erase i f) = insert i a f := by
  ext j; by_cases h:i = j
  subst j; simp
  rw [apply_insert_ne h, apply_insert_ne h, apply_erase_ne h]
@[simp] public theorem insert_insert_comm (h: i ≠ j) : insert i a (insert j b f) = insert j b (insert i a f) := by
  ext k
  by_cases hi:i = k <;> by_cases hj:j = k
  any_goals subst k
  subst j; contradiction
  simp [apply_insert_ne hj]
  simp [apply_insert_ne hi]
  any_goals simp [apply_insert_ne hi, apply_insert_ne hj]
@[simp] public theorem insert_self : insert i (f i) f = f := by
  ext k
  by_cases hi:i = k
  subst k; simp
  rw []
  simp [apply_insert_ne hi]

@[induction_eliminator]
public theorem ind
  {motive: DFinsupp α -> Prop}
  (zero : motive 0)
  (insert: ∀i a f, motive f -> motive (insert i a f))
  (f: DFinsupp α) : motive f := by
  induction f.support using Squash.ind with | _ h =>
  obtain ⟨support, hsupport⟩ := h
  induction support generalizing f with
  | nil =>
    apply cast _ zero
    show motive (DFinsupp.mk _ _) = _
    congr 1; ext i
    show 0 = f i
    symm; apply hsupport
    nofun
  | cons i' a ih =>
    have := ih (f.erase i') ?_
    rw [←insert_self (f := f), ←insert_erase_eq (i := i') (f := f)]
    apply insert; assumption
    intro i hi
    show erase i' f i = 0
    by_cases hi:i' = i
    subst i'; simp
    rw [apply_erase_ne hi];
    apply hsupport
    simp; apply And.intro
    apply Ne.symm; assumption
    assumption

variable [∀i, DecidableEq (α i)]

public def exact_support (f: DFinsupp α) : Finset I :=
  f.support.liftOn (fun supp => {
    toMultiset := supp.val.eraseDups.filter fun i => f i ≠ 0
    nodup := by
      apply Multiset.nodup_filter
      apply Multiset.nodup_eraseDups
  }) <| by
    intro a b h; dsimp
    ext i; change i ∈ Multiset.filter _ _ ↔ i ∈ Multiset.filter _ _
    simp [Multiset.mem_eraseDups]; intro hi; clear h
    apply Iff.intro
    · intro ha; apply Decidable.byContradiction
      intro hb
      have := b.property i hb
      contradiction
    · intro hb; apply Decidable.byContradiction
      intro ha
      have := a.property i ha
      contradiction

public theorem mem_exact_support {f: DFinsupp α} : ∀{i}, i ∈ f.exact_support ↔ f i ≠ 0 := by
  obtain ⟨f, supp⟩ := f
  induction supp using Squash.ind with | _ supp =>
  intro i;
  show i ∈ Multiset.filter _ _ ↔ f i ≠ _
  simp [Multiset.mem_eraseDups]
  apply Iff.intro And.right
  intro h; apply And.intro _ h
  apply Decidable.byContradiction
  intro g; apply h; apply supp.property
  assumption

end DFinsupp
