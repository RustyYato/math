module

public import Math.Data.Equiv.Defs
public import Math.Data.Finite.Algebra.Defs

import Math.Data.Equiv.Basic
import Math.Tactic.Basic

namespace Math.Equiv


theorem Nat.lt_of_mul_lt_mul_left : ∀ {a b c : ℕ}, a * b < a * c → b < c := by
  intro a b c h
  apply Nat.lt_of_sub_pos
  have := Nat.sub_pos_of_lt h
  rw [←Nat.mul_sub] at this
  apply Nat.pos_iff_ne_zero.mpr
  intro h; apply Nat.pos_iff_ne_zero.mp this
  rw [h, mul_zero]

theorem Nat.div_lt_of_lt_mul : ∀ {m n k : ℕ}, m < n * k → m / n < k := by
  intro m n k h
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  apply Nat.lt_of_le_of_lt _ h
  exact Nat.mul_div_le m n


def decode_pi (n: ℕ) (m: Fin n -> ℕ) (i: Fin (∏i, m i)) : ∀i, Fin (m i) :=
  match n with
  | 0 => nofun
  | n + 1 =>
    let f := decode_pi n (m ∘ Fin.succ) {
      val := i / m 0
      isLt := by
        apply Nat.div_lt_of_lt_mul
        dsimp; rw [←prod_succ]; exact i.isLt
    }
    fun
    | 0 => {
      val := i % m 0
      isLt := by
        apply Nat.mod_lt
        apply Nat.pos_of_ne_zero
        intro h
        obtain ⟨i, hi⟩ := i
        rw [prod_eq_zero h] at hi
        nomatch hi
    }
    | ⟨i + 1, hi⟩ => f ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem mul_add_lt (a b c k: ℕ) (h₀: a < k) (h₁: c < b)
  : a * b + c < k * b := by
  refine Nat.add_lt_of_lt_sub' ?_
  rw [←Nat.sub_mul, ←Nat.one_mul c]
  suffices 0 < k - a by
    apply Nat.mul_lt_mul_of_le_of_lt _ h₁
    assumption
    apply Nat.succ_le_of_lt
    assumption
  apply Nat.sub_pos_of_lt
  assumption

def encode_pi (n: ℕ) (m: Fin n -> ℕ) (f: ∀i, Fin (m i)) : Fin (∏i, m i) :=
  match n with
  | 0 => {
    val := 0
    isLt := by rw [prod_zero]; apply Nat.zero_lt_one
  }
  | n + 1 =>
    let m₀ := f 0
    let m₁ := encode_pi n (m ∘ Fin.succ) (fun i => f i.succ)
    {
      val := m₁ * m 0 + m₀.val
      isLt := by
        rw [prod_succ]
        rw [mul_comm (m 0)]
        apply mul_add_lt
        apply Fin.isLt
        apply Fin.isLt
    }

public def finPi (n: ℕ) (m: Fin n -> ℕ) : Fin (∏i, m i) ≃ ∀i, Fin (m i) where
  toFun := decode_pi _ _
  invFun := encode_pi _ _
  leftInv f := by
    ext1 i
    induction n with
    | zero => exact i.elim0
    | succ n ih =>
      unfold encode_pi; dsimp
      unfold decode_pi; dsimp
      match i with
      | ⟨0, _⟩ =>
        dsimp only
        ext; dsimp
        rw [Nat.mul_add_mod', Nat.mod_eq_of_lt]
        apply Fin.isLt
      | ⟨i + 1, hi⟩ =>
        dsimp only
        conv => {
          arg 1; arg 3; arg 1
          rw [add_comm, Nat.add_mul_div_right _ _ (f 0).pos,
            Nat.div_eq_of_lt (f 0).isLt, zero_add]
        }
        dsimp
        rw [ih]
        rfl
  rightInv f := by
    induction n with
    | zero =>
      unfold decode_pi
      unfold encode_pi
      ext;
      obtain ⟨i ,hi⟩ := f
      rw [prod_zero] at hi
      match i with
      | 0 => rfl
    | succ n ih =>
      unfold decode_pi encode_pi; ext; dsimp
      erw [ih (m ∘ Fin.succ)]
      show _ * _ + _ % _ = _
      dsimp; rw [Nat.div_add_mod']
