module

public import Math.Data.ZMod.Defs
public import Math.Data.Nat.Gcd
public import Math.Algebra.Semiring.Prime.Defs
public import Math.Algebra.Field.Defs.Basic

public meta import Math.Data.Nat.Prime
import Math.Data.Nat.Prime
import Math.Algebra.GroupWithZero.Defs.Lemmas

namespace Math.ZMod

variable {p: ℕ} [IsPrime p]

public instance [IsPrime p] : CheckedInv? (ZMod p) where
    checked_inv a _ := Nat.gcdB p a.val.natAbs

public instance : CheckedDiv? (ZMod p) where
    checked_div a b _ := a * b⁻¹?
public instance : CheckedZPow? (ZMod p) where
    checked_pow a n _ :=
      match n with
      | (n: ℕ) => a ^ n
      | .negSucc (n: ℕ) => (a⁻¹?) ^ (n + 1)

public instance : IsGroupWithZero (ZMod p) where
  div?_eq_mul_inv? _ _ _ := rfl
  zero_ne_one := by
    have := Nat.one_lt_prime p inferInstance
    rename_i hp
    match p, hp with | p + 2, _ => nofun
  powz?_ofNat _ _ := rfl
  powz?_negSucc _ _ _ := rfl
  inv?_mul_cancel a a_ne_zero := by
    obtain ⟨a, ha⟩ := a
    cases a with
    | negSucc a =>
      rw [Int.negSucc_emod_ofNat] at ha
      rw [Int.subNatNat_of_le] at ha
      contradiction
      apply Nat.succ_le_of_lt
      apply Nat.mod_lt
      refine Nat.ne_zero_iff_zero_lt.mp ?_
      apply NeZero.ne
    | ofNat a =>
      dsimp
      have := (Nat.prime_gcd_eq_one_or_dvd p a inferInstance).resolve_right <| by
        intro h
        rw [←Int.natCast_emod, Int.natCast_inj, Nat.mod_eq_zero_of_dvd h] at ha
        subst a; contradiction
      have := this ▸ Nat.bezout p a
      replace this := congrArg (fun x: ℤ => x % p) this
      rw [Int.mul_add_emod_self_left] at this
      ext; show (_: ℤ) = _
      show ((Nat.gcdB p a % p) * (a: ℤ) % p: ℤ) = _
      rw [Int.mul_emod, Int.emod_emod, ←Int.mul_emod, mul_comm, ←this]
      rw [←Int.natCast_emod]; rfl
public instance : IsField (ZMod p) where
