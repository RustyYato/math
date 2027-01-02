module

public import Math.Data.Poly.Ring
public import Math.Algebra.Monoid.Units

namespace Math.Poly

variable {P: Type*} [RingOps P] [IsRing P] [DecidableEq P]

public inductive IsUnitLeading (p: P[X]) : WithBot ℕ -> Type _ where
| bot : IsUnitLeading p ⊥
| of (d: ℕ) (u: Unit P) : p d = u.val -> IsUnitLeading p d

@[expose] public def mod.go (a b: P[X]) (u: Unit P) (bdeg: ℕ) (d: ℕ) : P[X] :=
  match d with
  | 0 => a
  | d + 1 =>
    if bdeg > d then
      a
    else if a d = 0 then
      mod.go a b u bdeg d
    else
      mod.go (a - (a d * u.inv) • b * X ^ (d - bdeg)) b u bdeg d

@[expose] public def mod' (a b: P[X]) (hb: IsUnitLeading b d) (hd: d = b.degree) : P[X] :=
  match hb with
  | .bot => a
  | .of d u hu =>
    mod.go a b u d (match a.degree with
    | .bot => 0
    | (d: ℕ) => d + 1)

@[expose] public def mod (a b: P[X]) (hb: IsUnitLeading b b.degree) : P[X] :=
  mod' a b hb rfl

@[expose] public def div.go (a b o: P[X]) (u: Unit P) (bdeg: ℕ) (d: ℕ) : P[X] :=
  match d with
  | 0 => o
  | d + 1 =>
    if bdeg > d then
      o
    else if a d = 0 then
      div.go a b o u bdeg d
    else
      div.go (a - (a d * u.inv) • b * X ^ (d - bdeg)) b
        (o + monomial (d - bdeg) (a d * u.inv)) u bdeg d

@[expose] public def div' (a b: P[X]) (hb: IsUnitLeading b d) (hd: d = b.degree) : P[X] :=
  match hb with
  | .bot => a
  | .of d u hu =>
    div.go a b 0 u d (match a.degree with
    | .bot => 0
    | (d: ℕ) => d + 1)

@[expose] public def div (a b: P[X]) (hb: IsUnitLeading b b.degree) : P[X] :=
  div' a b hb rfl
