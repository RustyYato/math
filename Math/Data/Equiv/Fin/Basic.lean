module

public import Math.Data.Equiv.Defs

import Math.Data.Equiv.Basic
import Math.Tactic.Basic

namespace Math.Equiv

public def finSum (n m: ℕ) : Fin (n + m) ≃ (Fin n ⊕ Fin m) where
  toFun x := if h:x.val < n then .inl ⟨x, h⟩ else .inr ⟨x - n, by omega⟩
  invFun
  |.inl x => x.castAdd m
  |.inr x => x.natAdd n
  leftInv x := by
    cases x <;> dsimp
    rw [dite_eq_left]; apply Fin.isLt
    rw [dite_eq_right]; congr; omega
    omega
  rightInv x := by
    dsimp
    by_cases h:x < n <;> simp [h]
    congr; omega

public theorem apply_finSum {n m: ℕ} (x: Fin (n + m)) : finSum n m x = if h:x.val < n then .inl ⟨x, h⟩ else .inr ⟨x - n, by omega⟩ := by
  rfl

@[simp] public theorem apply_finSum_symm_inl {n m: ℕ} (x: Fin n) : (finSum n m).symm (.inl x) = x.castLE (by omega) := by
  rfl
@[simp] public theorem apply_finSum_symm_inr {n m: ℕ} (x: Fin m) : (finSum n m).symm (.inr x) = x.natAdd n := by
  rfl

public def finProd (n m: ℕ) : Fin (n * m) ≃ (Fin n × Fin m) where
  toFun x := {
    fst := {
      val := x.val % n
      isLt := by
        obtain ⟨x, isLt⟩ := x
        refine Nat.mod_lt x ?_
        have := Nat.lt_of_le_of_lt (Nat.zero_le _) isLt
        exact Nat.pos_of_mul_pos_right this
    }
    snd := {
      val := x.val / n
      isLt := by
        refine (Nat.div_lt_iff_lt_mul ?_).mpr ?_
        have := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
        exact Nat.pos_of_mul_pos_right this
        apply Nat.lt_of_lt_of_eq x.isLt
        rw [Nat.mul_comm]
    }
  }
  invFun x := {
    val := x.snd.val * n + x.fst.val
    isLt := by
      cases m with
      | zero => exact x.snd.elim0
      | succ m =>
      apply Nat.lt_of_lt_of_le
      apply Nat.add_lt_add_of_le_of_lt
      apply Nat.mul_le_mul_right
      apply Nat.le_of_lt_succ
      exact x.snd.isLt
      exact x.fst.isLt
      apply Nat.le_of_eq
      rw [Nat.mul_succ, Nat.mul_comm]
  }
  leftInv x := by
    ext <;> dsimp
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt]
    exact x.fst.isLt
    rw [Nat.mul_comm, Nat.mul_add_div, Nat.div_eq_of_lt, Nat.add_zero]
    exact x.fst.isLt
    exact x.fst.pos
  rightInv x := by
    ext; dsimp
    rw [Nat.div_add_mod']

theorem mul_add_lt (a b c k: ℕ) (h₀: a < (b + 1) ^ k) (h₁: c < b + 1)
  : a * (b + 1) + c < (b + 1) ^ k * (b + 1) := by
  refine Nat.add_lt_of_lt_sub' ?_
  rw [←Nat.sub_mul, ←Nat.one_mul c]
  suffices 0 < (b + 1) ^ k - a by
    apply Nat.mul_lt_mul_of_le_of_lt _ h₁
    assumption
    apply Nat.succ_le_of_lt
    assumption
  apply Nat.sub_pos_of_lt
  assumption

public def finFunc (n m: ℕ) : Fin (m ^ n) ≃ (Fin n -> Fin m) where
  toFun x i := {
    val := (x.val / m ^ i.val) % m
    isLt := by
      obtain ⟨x, hx⟩ := x
      obtain ⟨i, hi⟩ := i
      dsimp
      apply Nat.mod_lt
      cases m
      cases n
      contradiction
      contradiction
      apply Nat.zero_lt_succ
  }
  invFun f := {
    val := Fin.foldr n (fun i acc => acc * m + f i) 0
    isLt := by
      cases m with
      | zero =>
        cases n
        rw [Fin.foldr_zero]; apply Nat.zero_lt_succ
        exact (f 0).elim0
      | succ m =>
      induction n with
      | zero =>
        rw [Fin.foldr_zero, Nat.pow_zero]
        apply Nat.zero_lt_succ
      | succ n ih =>
        rw [Fin.foldr_succ]
        apply Nat.lt_of_lt_of_le
        apply mul_add_lt
        · apply ih
        · apply Fin.isLt
        · rw [Nat.pow_succ]
          apply Nat.mul_le_mul_right
          apply Nat.le_refl
  }
  leftInv f := by
    ext i; dsimp
    induction n with
    | zero => exact i.elim0
    | succ n ih =>
      rw [Fin.foldr_succ]
      cases i using Fin.cases with
      | zero =>
        dsimp
        rw [Nat.div_one, Nat.mul_add_mod', Nat.mod_eq_of_lt]
        apply Fin.isLt
      | succ i =>
        dsimp
        rw [Nat.pow_succ', ←Nat.div_div_eq_div_mul,
          Nat.mul_comm _ m, Nat.mul_add_div, Nat.div_eq_of_lt  (b := m),
          Nat.add_zero]
        apply ih
        apply Fin.isLt
        exact (f 0).pos
  rightInv x := by
    ext; dsimp; obtain ⟨x, x_lt⟩ := x
    dsimp
    induction n generalizing x with
    | zero =>
      rw [Fin.foldr_zero]
      match x with
      | 0 => rfl
    | succ n ih =>
      rw [Fin.foldr_succ]
      conv => {
        arg 1; arg 1; arg 1; arg 2; intro i acc
        dsimp
        rw [Nat.pow_succ', ←Nat.div_div_eq_div_mul]
      }
      dsimp; rw [Nat.div_one]
      rw [ih, Nat.div_add_mod']
      refine (Nat.div_lt_iff_lt_mul ?_).mpr x_lt
      cases m
      contradiction
      apply Nat.zero_lt_succ

@[expose] public def finSub (n m: ℕ) (h: n ≤ m) : Fin m ≃ (Fin n ⊕ Fin (m - n)) where
  toFun i :=
    if h:i.val < n then .inl ⟨i, h⟩ else .inr ⟨i - n, by
      refine Nat.sub_lt_sub_right ?_ ?_
      exact Nat.not_lt.mp h
      exact i.isLt⟩
  invFun
  | .inl i => i.castLE h
  | .inr i => (i.addNat n).cast (Nat.sub_add_cancel h)
  leftInv i := by
    cases i with
    | inl i =>
      dsimp; rw [dite_eq_left]
      exact i.isLt
    | inr i =>
      dsimp; rw [dite_eq_right]
      congr; rw [Nat.add_sub_cancel]
      refine Nat.le_lt_asymm ?_
      exact Nat.le_add_left n ↑i
  rightInv i := by
    dsimp
    by_cases h:i < n
    rw [dite_eq_left h]; rfl
    rw [dite_eq_right h]; dsimp
    congr; rw [Nat.sub_add_cancel]
    exact Nat.not_lt.mp h
