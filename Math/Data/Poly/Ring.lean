module

public import Math.Data.Poly.Defs
public import Math.Algebra.Ring.Defs.Basic

import Math.Algebra.Ring.Defs.Lemmas
import Math.Algebra.Ring.Defs.Hom

namespace Math.Poly

variable [RingOps P] [IsRing P]

public instance : Neg P[X] where
  neg p := {
    toFun i := -p i
    toSpec := p.toSpec.lift fun hp => Squash.mk {
      degree_p1 := hp.degree_p1
      degree_p1_spec := by
        intro i hi
        change -(p.toFun i) = 0
        rwa [hp.degree_p1_spec i, neg_zero]
    }
  }

public instance : Sub P[X] where
  sub a b := (a + -b).copy (fun i => a i - b i) <| by
    intro i; rw [sub_eq_add_neg]; rfl

public instance : SMul ℤ P[X] where
  smul n a := (
    match n with
    | (n: ℕ) => n • a
    | Int.negSucc n => -((n + 1) • a)
  ).copy (fun i => n • a i) <| by
    intro i; cases n
    dsimp; rw [ofNat_zsmul]; rfl
    dsimp; rw [negSucc_zsmul]; rfl

public instance : IntCast P[X] where
  intCast n := C n

instance : IsAddGroup P[X] where
  neg_add_cancel a := by ext i; apply neg_add_cancel
  sub_eq_add_neg a b := by ext i; apply sub_eq_add_neg
  ofNat_zsmul a b := by ext i; apply ofNat_zsmul
  negSucc_zsmul a b := by ext i; apply negSucc_zsmul

public instance : IsRing P[X] where
  intCast_ofNat n := by show C _ = C _; rw [intCast_ofNat]
  intCast_negSucc n := by show C _ = -C _; rw [intCast_negSucc, map_neg]
