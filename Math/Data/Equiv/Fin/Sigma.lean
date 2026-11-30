module

public import Math.Data.Equiv.Defs
public import Math.Data.Finite.Algebra.Defs

import Math.Data.Equiv.Basic
import Math.Tactic.Basic

namespace Math.Equiv

def decode_sigma (n: ℕ) (m: Fin n -> ℕ) (i: ℕ) (hi: i < ∑i, m i) : Σi, Fin (m i) :=
  match n with
  | 0 => by
    rw [sum_empty] at hi
    nomatch hi
  | n + 1 =>
    if h:i < m 0 then
      ⟨0, i, h⟩
    else
      let x := decode_sigma n (m ∘ Fin.succ) (i - m 0) (by
        dsimp
        apply Nat.sub_lt_left_of_lt_add
        apply Nat.le_of_not_lt; assumption
        rwa [←sum_succ])
      ⟨x.fst.succ, x.snd⟩

theorem le_sum (n: ℕ) (m: Fin n -> ℕ) : ∀i, m i ≤ ∑i, m i := by
  induction n with
  | zero => nofun
  | succ n ih =>
    intro i; rw [sum_succ]
    cases i using Fin.cases with
    | zero => apply Nat.le_add_right
    | succ i =>
      apply Nat.le_trans _ (Nat.le_add_left _ _)
      apply ih (m := m ∘ Fin.succ)

theorem decode_sigma_succ_zero (n: ℕ) (m: Fin (n + 1) -> ℕ) (i: ℕ) (hi: i < m 0) :
  decode_sigma (n + 1) m i (by
    apply Nat.lt_of_lt_of_le hi
    apply le_sum) = ⟨0, _, hi⟩  := by
  unfold decode_sigma
  dsimp; rw [dite_eq_left hi]

theorem decode_sigma_succ_succ (n: ℕ) (m: Fin (n + 1) -> ℕ) (i: ℕ) (hi': m 0 ≤ i) (hi: i < ∑i, m i) :
  decode_sigma (n + 1) m i hi =
    let ⟨x, x'⟩ := decode_sigma n (m ∘ Fin.succ) (i - m 0) (by
      apply Nat.sub_lt_left_of_lt_add
      assumption
      dsimp; rwa [←sum_succ])
    ⟨x.succ, x'⟩ := by
  conv => { lhs; unfold decode_sigma }
  dsimp; rw [dite_eq_right]
  exact Nat.not_lt_of_le hi'

theorem decode_sigma_congr (n: ℕ) (m: Fin n -> ℕ) (i j: ℕ) (hi: i < ∑i, m i) (heq: i = j) :
  decode_sigma n m i hi =
  decode_sigma n m j (heq ▸ hi) := by
  subst j; rfl

variable (n: ℕ) (m: Fin n -> ℕ)

theorem finSigma_rightInv
  (i: ℕ) (hi: i < ∑i, m i) (x: Σi: Fin n, Fin (m i))
  (hx: x = decode_sigma n m i hi)
  : (∑j: Fin x.fst, m (Fin.castLE (by omega) j)) + ↑x.snd = i := by
  induction n generalizing i with
  | zero => exact x.fst.elim0
  | succ n ih =>
    by_cases cmp_i_m0:i < m 0
    · rw [decode_sigma_succ_zero _ _ _ cmp_i_m0] at hx
      subst x; simp only [Fin.val_zero]
      rw [sum_empty]; rw [zero_add]
    · rw [decode_sigma_succ_succ _ _ _ (Nat.le_of_not_lt cmp_i_m0) hi] at hx
      obtain ⟨x, y⟩ := x
      dsimp
      replace ih := ih (m ∘ Fin.succ) (i - m 0) (by
        apply Nat.sub_lt_left_of_lt_add
        apply Nat.le_of_not_lt; assumption
        dsimp; rwa [←sum_succ])
      cases x using Fin.cases with
      | zero => nomatch (Sigma.mk.inj hx).left
      | succ x =>
        replace ih := ih ⟨x, y⟩ ?_
        dsimp at *; rw [sum_succ, add_assoc]
        simp only [Fin.castLE_zero, Fin.castLE_succ]; omega
        cases Fin.succ_inj.mp (Sigma.mk.inj hx).left
        congr 1; apply eq_of_heq
        apply (Sigma.mk.inj hx).right

public def finSigma : Fin (∑i, m i) ≃ Σi, Fin (m i) where
  toFun i := decode_sigma n m i i.isLt
  invFun x := {
    val := (∑i: Fin x.fst.val, m (i.castLE <|
      Nat.le_of_lt x.fst.isLt)) + x.snd.val
    isLt := by
      let eqv : Fin n ≃ (Fin (x.fst.val) ⊕ Fin (n - (x.fst.val))) :=
        Equiv.fin_cast (m := (x.fst.val) + (n - (x.fst.val))) (by omega) |>.trans
        (Equiv.finSum _ _)
      rw [sum_eqv (eqv := eqv.symm), sum_tsum]
      apply Nat.add_lt_add_of_le_of_lt
      apply Nat.le_of_eq
      · simp [eqv]
      · apply Nat.lt_of_lt_of_le
        apply x.snd.isLt
        apply flip Nat.le_trans
        apply le_sum _ _ ⟨0, by omega⟩
        simp [eqv]
  }
  leftInv x := by
    obtain ⟨i, x⟩ := x; dsimp
    induction n with
    | zero => exact i.elim0
    | succ n ih =>
      cases i using Fin.cases with
      | zero =>
        rw [decode_sigma_succ_zero]
        congr
        dsimp
        erw [sum_zero, zero_add]
        erw [sum_zero, zero_add]
        exact x.isLt
      | succ i =>
        rw [decode_sigma_succ_succ]
        generalize hX:decode_sigma n (m ∘ Fin.succ) _ _ = X
        rw [decode_sigma_congr (j := (∑j: Fin i, m (j.castLE (by
          omega)).succ) + x.val) (heq := by
          erw [sum_succ]
          rw [add_assoc]
          simp)] at hX
        · dsimp
          erw [ih (m ∘ Fin.succ)] at hX
          subst X; rfl
        · erw [sum_succ]
          simp; rw [add_assoc]
          apply Nat.le_add_right
  rightInv := by
    intro ⟨i, hi⟩
    ext; dsimp
    apply finSigma_rightInv
    rfl
