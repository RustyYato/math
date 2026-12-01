module

public import Math.Data.Finite.Defs
public import Math.Data.Multiset.Defs

import Math.Data.ENat.Card

namespace Math

public def collect [Fintype ι] (f: ι -> α) : Multiset α :=
  Fintype.fold (fun i => (f i::ₘ ·)) (by
    intro i j a; rw [Multiset.cons_comm]) .nil

section Syntax

open Lean
open TSyntax.Compat

macro "⋃₀ " xs:explicitBinders ", " b:term:60 : term => expandExplicitBinders ``collect xs b

@[app_unexpander collect] public meta def unexpand_collect : Lean.PrettyPrinter.Unexpander
  | `($(_) fun $x:ident => ⋃₀ $xs:binderIdent*, $b) => `(⋃₀ $x:ident $xs:binderIdent*, $b)
  | `($(_) fun $x:ident => $b)                     => `(⋃₀ $x:ident, $b)
  | `($(_) fun ($x:ident : $t) => $b)              => `(⋃₀ ($x:ident : $t), $b)
  | _                                              => throw ()

end Syntax

public theorem collect_bij {ft: Fintype ι} [ft': Fintype ι'] (f: ι -> α) (bij: Bijection ι' ι) : ⋃₀i: ι, f i = ⋃₀i: ι', f (bij i) := by
  unfold collect; rw [Fintype.fold_bij (bij := bij)]

public theorem collect_eqv {ft: Fintype ι} [ft': Fintype ι'] (f: ι -> α) (eqv: ι' ≃ ι) : ⋃₀i: ι, f i = ⋃₀i: ι', f (eqv i) := by
  unfold collect; rw [Fintype.fold_eqv (eqv := eqv)]
  congr; ext i a; dsimp; rw [Equiv.symm_apply]

public theorem collect_empty {ft: Fintype ι} [IsEmpty ι] (f: ι -> α) : ⋃₀i: ι, f i = .nil := by
  unfold collect; rw [Fintype.fold_eqv (eqv := Equiv.empty _ (Fin 0)), Fintype.fold_zero]

public theorem collect_zero (f: Fin 0 -> α) : ⋃₀i, f i = .nil := by
  apply collect_empty

public theorem collect_succ (f: Fin (n + 1) -> α) : ⋃₀i: Fin (n + 1), f i = f 0 ::ₘ ⋃₀i: Fin n, f i.succ := by
  unfold collect; rw [Fintype.fold_succ]

public theorem collect_succ_last (f: Fin (n + 1) -> α) : ⋃₀i: Fin (n + 1), f i = f (.last _) ::ₘ ⋃₀i: Fin n, f i.castSucc := by
  unfold collect; rw [Fintype.fold_succ_last]

public theorem collect_option [ft: Fintype ι] (f: Option ι -> α) :
  ⋃₀i, f i = f .none ::ₘ ⋃₀i, f (.some i) := by
  induction ft.toBijection using Squash.ind with | _ bij =>
  rw [collect_bij (bij := bij),
    collect_bij (bij := Bijection.congr_option bij),
    collect_eqv (eqv := Equiv.fin_succ)
  ]
  unfold collect
  rw [Fintype.fold_succ]; rfl

theorem collect_finsum
  (n m: ℕ) (f: Fin n ⊕ Fin m -> α) :
  ⋃₀i, f (Equiv.finSum n m i) = (⋃₀i, f (.inl i)) ++ ⋃₀i, f (.inr i) := by
  induction m with
  | zero =>
    rw [collect_zero, Multiset.append_nil (α := α)]
    congr; ext i; dsimp
    rw [Equiv.apply_finSum, dite_eq_left]; rfl
  | succ m ih =>
    let eqv : Fin (n + (m + 1)) ≃ Option (Fin (n + m)) :=
      Equiv.fin_castSucc
    rw [collect_succ_last, Multiset.append_cons (f _), ←Multiset.cons_append (α := α), collect_eqv (eqv := eqv.symm)]
    rw [collect_option, Multiset.cons_append]
    congr 2; simp [eqv, Equiv.apply_finSum]
    rw [dite_eq_right]; rfl; apply Nat.not_lt_of_le (Nat.le_add_right _ _)
    let f' : Fin n ⊕ Fin m -> α
    | .inl x => f (.inl x)
    | .inr x => f (.inr x.castSucc)
    change _ = (⋃₀i, f' (.inl i)) ++ ⋃₀i, f' (.inr i)
    rw [←ih]
    congr; ext i; simp [eqv]
    simp [Equiv.apply_finSum]
    split <;> simp [f']

public theorem collect_tcollect
  {ft: Fintype (ι₀ ⊕ ι₁)} [ft₀: Fintype ι₀] [ft₁: Fintype ι₁] (f: ι₀ ⊕ ι₁ -> α) : ⋃₀i, f i = (⋃₀i, f (.inl i)) ++ ⋃₀i, f (.inr i) := by
  induction Fintype.toBijection ι₀ using Squash.ind with | _ f₀ =>
  induction Fintype.toBijection ι₁ using Squash.ind with | _ f₁ =>
  let bij := (Bijection.congr_sum f₀ f₁)
    |>.comp (Equiv.finSum (Fintype.card ι₀) (Fintype.card ι₁)).toBijection
  rw [collect_bij (bij := bij), collect_bij (bij := f₀), collect_bij (bij := f₁)]
  apply collect_finsum
    (n := Fintype.card ι₀) (m := Fintype.card ι₁)
    (fun i => f (Bijection.congr_sum f₀ f₁ i))

theorem fin_mem_collect_iff (f: Fin n -> α) : x ∈ ⋃₀i, f i ↔ ∃i, f i = x := by
  induction n with
  | zero =>
    rw [collect_empty]
    apply Iff.intro nofun nofun
  | succ n ih =>
    simp [collect_succ]
    apply Iff.intro
    · intro h; rcases h with h | h
      exists 0; symm; assumption
      have ⟨i, hi⟩ := (ih _).mp h
      exact ⟨_, hi⟩
    · intro ⟨i, hi⟩
      cases i using Fin.cases
      left; exact hi.symm
      right; apply (ih _).mpr
      refine ⟨_, by assumption⟩
public theorem mem_collect_iff [Fintype ι] (f: ι -> α) : x ∈ ⋃₀i, f i ↔ ∃i, f i = x := by
  induction Fintype.toBijection ι using Squash.ind with | _ bij =>
  rw [collect_bij (bij := bij)]
  apply Iff.trans (fin_mem_collect_iff _)
  apply Iff.intro
  intro ⟨i, h⟩; exists bij i
  intro ⟨i, h⟩; obtain ⟨i, rfl⟩ := bij.surj i; exists i
public theorem mem_collect [Fintype ι] (f: ι -> α) : f i ∈ ⋃₀i, f i := by
  apply (mem_collect_iff _).mpr
  exists i

public theorem Infinite.of_surj [ExcludedMiddleEq β] [Infinite β] (f: Surjection α β) : Infinite α where
  notFinite finite := by
    rw [finite_iff_nonempty_fintype] at finite
    obtain ⟨ft⟩ := finite
    let all := ⋃₀i, f i
    have (b: β) : b ∈ all := by
      apply (mem_collect_iff _).mpr
      apply f.surj
    replace all : ∃as: Multiset β, ∀a, a ∈ as := ⟨all, this⟩
    obtain ⟨all, hall⟩ := all
    induction all using Multiset.ind with | _ all =>
    have := Finite.of_list hall
    exact Infinite.notFinite this

theorem Infinite.embeds_fin [LEM] [Infinite β] : Nonempty (Fin n ↪ β) := by
  induction n with
  | zero =>
    exact ⟨{
      toFun := nofun
      injective := nofun
    }⟩
  | succ n ih =>
    obtain ⟨f⟩ := ih
    have : ∃b, ∀i, f i ≠ b := by
      apply LEM.byContradiction
      intro h; simp only [ne_eq, not_exists, LEM.not_forall, LEM.not_not] at h
      have f' : Bijection (Fin n) β := {
        f with
        surjective := h
      }
      exact Infinite.notFinite (Finite.ofBijection f')
    obtain ⟨b, hb⟩ := this
    exact ⟨{
      toFun
      | 0 => b
      | ⟨i + 1, hi⟩ => f ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      injective := by
        intro a b h; dsimp at h
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | ⟨a + 1, _⟩, ⟨b + 1, _⟩ =>
          have := Fin.mk.inj (f.inj h)
          congr
        | ⟨0, _⟩, ⟨b + 1, _⟩ =>
          dsimp only at h
          exfalso; apply hb; exact h.symm
        | ⟨a + 1, _⟩, ⟨0, _⟩ =>
          dsimp only at h
          exfalso; apply hb; exact h
    }⟩

public theorem Infinite.embeds_finite [LEM] (α β: Type*) [DecidableEq α] [ft: Finite α] [Infinite β] : Nonempty (α ↪ β) := by
  rw [finite_iff_nonempty_fintype] at ft
  obtain ⟨ft⟩ := ft
  induction ft.toEquiv using Squash.ind with | _ eqv =>
  have ⟨f⟩ := Infinite.embeds_fin (n := Fintype.card α) (β := β)
  exact ⟨Embedding.comp f <| { toFun := eqv.symm, injective := eqv.symm.inj }⟩

public theorem Infinite.of_embed [LEM] [DecidableEq β] [Infinite α] (f: α ↪ β) : Infinite β where
  notFinite finite := by
    have ⟨emb⟩ := Infinite.embeds_finite (Option β) α
    replace emb := emb.trans f
    rw [finite_iff_nonempty_fintype ] at finite
    obtain ⟨finite⟩ := finite
    exact Nat.not_lt_of_le (Fintype.card_le_of_embed emb) (Nat.lt_succ_self _)
