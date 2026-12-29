module

public import Math.Algebra.Algebra.Defs.Basic
public import Math.Algebra.Ring.Defs.Basic

import Math.Algebra.Ring.Defs.Hom
import Math.Algebra.Ring.Defs.Lemmas
import Math.Algebra.Module.Ring

namespace Math

variable [RingOps R] [IsRing R]

public inductive GaSign where
| pos | zero | neg

@[expose, coe] public def GaSign.cast : GaSign -> R
| .pos => 1
| .zero => 0
| .neg => -1

public instance : Coe GaSign R where
  coe := GaSign.cast

public inductive GeometricAlgebra (R: Type u) : List GaSign -> Type u where
| leaf (r: R) : GeometricAlgebra R []
| node (a b: GeometricAlgebra R xs) : GeometricAlgebra R (x::xs)

namespace GeometricAlgebra

@[expose] public def add : GeometricAlgebra R xs -> GeometricAlgebra R xs -> GeometricAlgebra R xs
| .leaf a, .leaf b => .leaf (a + b)
| .node a b, .node c d => .node (a.add c) (b.add d)

@[expose] public def sub : GeometricAlgebra R xs -> GeometricAlgebra R xs -> GeometricAlgebra R xs
| .leaf a, .leaf b => .leaf (a - b)
| .node a b, .node c d => .node (a.sub c) (b.sub d)

@[expose] public def neg : GeometricAlgebra R xs -> GeometricAlgebra R xs
| .leaf a => .leaf (-a)
| .node a b => .node a.neg b.neg

@[expose] public def smul [SMul S R] (s: S) : GeometricAlgebra R xs -> GeometricAlgebra R xs
| .leaf a => .leaf (s • a)
| .node a b => .node (a.smul s) (b.smul s)

@[expose] public def scalar (r: R) : ∀{xs}, GeometricAlgebra R xs
| [] => .leaf r
| _::_ => .node (scalar r) (scalar 0)

public instance : Zero (GeometricAlgebra R xs) where
  zero := .scalar 0
public instance : One (GeometricAlgebra R xs) where
  one := .scalar 1
public instance : NatCast (GeometricAlgebra R xs) where
  natCast n := .scalar (n: R)
public instance : IntCast (GeometricAlgebra R xs) where
  intCast n := .scalar (n: R)
public instance [SMul S R] : SMul S (GeometricAlgebra R xs) where
  smul := smul
public instance : Neg (GeometricAlgebra R xs) where
  neg := neg
public instance : Add (GeometricAlgebra R xs) where
  add := add
public instance : Sub (GeometricAlgebra R xs) where
  sub := sub
public instance : AddGroupOps (GeometricAlgebra R xs) := inferInstance

omit [IsRing R] in
@[simp] public theorem add_eq (a b: GeometricAlgebra R xs) : a.add b = a + b := rfl
omit [RingOps R] [IsRing R] in
@[simp] public theorem smul_eq [SMul S R] (s: S) (a: GeometricAlgebra R xs) : a.smul s = s • a := rfl

@[expose] public def scalarAddHom : R →+₁ GeometricAlgebra R xs where
  toFun r := scalar r
  map_zero := rfl
  map_one := rfl
  map_add a b := by
    induction xs generalizing a b with
    | nil => rfl
    | cons _ _  ih =>
      change node _ _ = node (scalar a + scalar b) (scalar 0 + scalar 0)
      rw [←ih, ←ih, add_zero]

public instance : IsAddComm (GeometricAlgebra R xs) where
  add_comm a b := by
    induction xs with
    | nil =>
      cases a ; cases b
      change leaf _ = leaf _; rw [add_comm]
    | cons _ _ ih =>
      cases a ; cases b
      change node _ _ = node _ _
      congr 1 <;> apply ih
public instance : IsAddGroup (GeometricAlgebra R xs) where
  add_assoc a b c := by
    induction xs with
    | nil =>
      cases a ; cases b ; cases c
      change leaf _ = leaf _; rw [add_assoc]
    | cons _ _ ih =>
      cases a ; cases b ; cases c
      change node _ _ = node _ _
      congr 1 <;> apply ih
  add_zero a := by
    induction xs with
    | nil =>
      cases a ;
      change leaf _ = leaf _; rw [add_zero]
    | cons _ _ ih =>
      cases a
      change node _ _ = node _ _
      congr 1 <;> apply ih
  zero_add a := by
    induction xs with
    | nil =>
      cases a ;
      change leaf _ = leaf _; rw [zero_add]
    | cons _ _ ih =>
      cases a
      change node _ _ = node _ _
      congr 1 <;> apply ih
  sub_eq_add_neg a b := by
    induction xs with
    | nil =>
      cases a ; cases b
      change leaf _ = leaf _; rw [sub_eq_add_neg]
    | cons _ _ ih =>
      cases a ; cases b
      change node _ _ = node _ _
      congr 1 <;> apply ih
  neg_add_cancel a := by
    induction xs with
    | nil =>
      cases a
      change leaf _ = leaf _; rw [neg_add_cancel]
    | cons _ _ ih =>
      cases a
      change node _ _ = node _ _
      congr 1 <;> apply ih
  zero_nsmul a := by
    induction xs with
    | nil =>
      cases a
      change leaf _ = leaf _; rw [zero_nsmul]
    | cons _ _ ih =>
      cases a
      change node _ _ = node _ _
      congr 1 <;> apply ih
  succ_nsmul a n := by
    induction xs with
    | nil =>
      cases a
      change leaf _ = leaf _; rw [succ_nsmul]
    | cons _ _ ih =>
      cases a
      change node _ _ = node _ _
      congr 1 <;> apply ih
  ofNat_zsmul a n := by
    induction xs with
    | nil =>
      cases a
      change leaf _ = leaf _; rw [ofNat_zsmul]
    | cons _ _ ih =>
      cases a
      change node _ _ = node _ _
      congr 1 <;> apply ih
  negSucc_zsmul a n := by
    induction xs with
    | nil =>
      cases a
      change leaf _ = leaf _; rw [negSucc_zsmul]
    | cons _ _ ih =>
      cases a
      change node _ _ = node _ _
      congr 1 <;> apply ih
public instance : IsAddGroupWithOne (GeometricAlgebra R xs) where
  natCast_zero := by
    change scalarAddHom _ = scalarAddHom _
    rw [natCast_zero]
  natCast_succ n := by
    change scalarAddHom _ = (scalarAddHom _) + scalarAddHom 1
    rw [natCast_succ, map_add]
  intCast_ofNat n := by
    change scalar _ = scalar _
    rw [intCast_ofNat]
  intCast_negSucc n := by
    change scalarAddHom _ = -scalarAddHom _
    rw [intCast_negSucc, map_neg]

@[expose] public def basis_mul : GeometricAlgebra R xs -> GeometricAlgebra R xs
| .leaf a => .leaf a
| .node a b => .node a.basis_mul (-b).basis_mul

@[simp] public theorem basis_mul_scalar (r: R) : basis_mul (xs := xs) (scalar r) = scalar r := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    unfold scalar basis_mul
    show node _ (basis_mul (-scalarAddHom 0)) = _
    rw [ih, ←map_neg, neg_zero]; congr; apply ih

@[expose] public def mul : ∀{xs}, GeometricAlgebra R xs -> GeometricAlgebra R xs -> GeometricAlgebra R xs
| [], .leaf a, .leaf b => .leaf (a * b)
| x::_, .node a b, .node c d =>
  -- (a + b j) * (c * d j)
  -- a * c + b j * c + a * d j + b j * d j
  -- a * c + b * c.basis_mul j + a * d j + b * d.basis_mul j j
  -- (a * c + b * d.basis_mul j j) + (b * c.basis_mul + a * d) j
  .node (a.mul c + (x: R) • (b.mul d.basis_mul))
    (b.mul c.basis_mul + a.mul d)

public instance : Mul (GeometricAlgebra R xs) where
  mul := mul

omit [IsRing R] in
@[simp] public theorem mul_eq (a b: GeometricAlgebra R xs) : a.mul b = a * b := rfl

@[simp] public theorem basis_mul_zero : basis_mul (0: GeometricAlgebra R xs) = 0 := basis_mul_scalar _
@[simp] public theorem basis_mul_one : basis_mul (1: GeometricAlgebra R xs) = 1 := basis_mul_scalar _
@[simp] public theorem basis_mul_add (a b: GeometricAlgebra R xs) : basis_mul (a + b) = a.basis_mul + b.basis_mul := by
  induction xs with
  | nil => cases a; cases b; rfl
  | cons x xs ih =>
    cases b with | node c d =>
    cases a with | node a b =>
    change node _ _ = node _ _; dsimp
    rw [←neg_add_neg, ih, ih]
@[simp] public theorem basis_mul_neg (a: GeometricAlgebra R xs) : (-a).basis_mul = -a.basis_mul := by
  let f : GeometricAlgebra R xs →+ GeometricAlgebra R xs := {
    toFun := basis_mul
    map_zero := basis_mul_zero
    map_add := basis_mul_add
  }
  show f (-a) = -f a
  rw [map_neg]
-- @[simp] public theorem basis_mul_smul
--   [SemiringOps S] [IsSemiring S] [SMul S R] [IsModule S R]
--   (s: S) (a: GeometricAlgebra R xs) : (s • a).basis_mul = s • a.basis_mul := by
--   induction xs with
--   | nil => cases a; rfl
--   | cons x xs ih =>
--     cases a with | node a b =>
--     change node _ _ = node _ _; dsimp
--     rw [basis_mul_neg, ih, ih, ←smul_neg]
--     sorry
@[simp] public theorem basis_mul_involute (a: GeometricAlgebra R xs) : a.basis_mul.basis_mul = a := by
  induction xs with
  | nil => cases a; rfl
  | cons x xs ih =>
    cases a with | node a b =>
    change node _ _ = node _ _
    rw [ih, basis_mul_neg, ih, neg_neg]
-- @[simp] public theorem basis_mul_mul (a b: GeometricAlgebra R xs) : basis_mul (a * b) = a.basis_mul * b.basis_mul := by
--   induction xs with
--   | nil => cases a; cases b; rfl
--   | cons x xs ih =>
--     cases b with | node c d =>
--     cases a with | node a b =>
--     change node _ _ = node _ _; dsimp
--     simp only [←neg_add_neg, basis_mul_involute,
--       basis_mul_add, basis_mul_neg, ih]
--     congr 1; congr 1
--     · rw [basis_mul_smul]
--       sorry
--     · sorry

instance
  [SemiringOps S] [IsSemiring S]
  [SMul S R] [IsModule S R]
  : IsModule S (GeometricAlgebra R xs) where
  one_smul a := by
    induction xs with
    | nil => cases a; change leaf _ = leaf _; rw [one_smul]
    | cons _ _ ih =>
      cases a; change node _ _ = node _ _
      congr <;> apply ih
  mul_smul r s a := by
    induction xs generalizing r s with
    | nil => cases a; change leaf _ = leaf _; rw [mul_smul]
    | cons _ _ ih =>
      cases a; change node _ _ = node _ _
      congr 1 <;> apply ih
  zero_smul a := by
    induction xs with
    | nil => cases a; change leaf _ = leaf _; rw [zero_smul]
    | cons _ _ ih =>
      cases a; change node _ _ = node _ _
      congr 1 <;> apply ih
  add_smul r s a := by
    induction xs generalizing r s with
    | nil => cases a; change leaf _ = leaf _; rw [add_smul]
    | cons _ _ ih =>
      cases a; change node _ _ = node _ _
      congr 1 <;> apply ih
  smul_zero r := by
    induction xs generalizing r with
    | nil => change leaf _ = leaf _; rw [smul_zero]
    | cons _ _ ih =>
      change node _ _ = node _ _
      congr <;> apply ih
  smul_add r a b := by
    induction xs generalizing r with
    | nil => cases a; cases b; change leaf _ = leaf _; rw [smul_add]
    | cons _ _ ih =>
      cases a; cases b; change node _ _ = node _ _
      congr 1 <;> apply ih

instance : IsLawfulZeroMul (GeometricAlgebra R xs) where
  mul_zero a := by
    induction xs with
    | nil =>
      cases a
      change leaf _= leaf _
      rw [mul_zero]
    | cons x xs ih =>
      cases a with | node a b =>
      change node
        (a * 0 + (x: R) • (b * basis_mul 0))
        (b * basis_mul 0 + a * 0) = node 0 0
      rw [basis_mul_zero, ih, ih, add_zero, smul_zero, add_zero]
  zero_mul a := by
    induction xs with
    | nil =>
      cases a
      change leaf _= leaf _
      rw [zero_mul]
    | cons x xs ih =>
      cases a with | node a b =>
      change node
        (0 * a + (x: R) • (0 * basis_mul b))
        (0 * basis_mul a + 0 * b) = node 0 0
      iterate 4 rw [ih]
      rw [smul_zero, add_zero]

instance : IsLawfulOne (GeometricAlgebra R xs) where
  mul_one a := by
    induction xs with
    | nil =>
      cases a
      change leaf _= leaf _
      rw [mul_one]
    | cons x xs ih =>
      cases a with | node a b =>
      change node
        (a * 1 + (x: R) • (b * basis_mul 0))
        (b * basis_mul 1 + a * 0) = node a b
      rw [basis_mul_zero, mul_zero, smul_zero, add_zero,
        ih, basis_mul_one, mul_zero, add_zero, ih]
  one_mul a := by
    induction xs with
    | nil =>
      cases a
      change leaf _= leaf _
      rw [one_mul]
    | cons x xs ih =>
      cases a with | node a b =>
      change node
        (1 * a + (x: R) • (0 * basis_mul b))
        (0 * basis_mul a + 1 * b) = node a b
      rw [zero_mul, smul_zero, add_zero, zero_mul, zero_add,
        ih, ih]

instance : IsLeftDistrib (GeometricAlgebra R xs) where
  mul_add k a b := by
    induction xs with
    | nil =>
      cases k; cases a; cases b
      change leaf _ = leaf _
      rw [mul_add]
    | cons x xs ih =>
      cases k with | node k₀ k₁ =>
      cases b with | node c d =>
      cases a with | node a b =>
      change node _ _ = node _ _; dsimp
      iterate 2 rw [basis_mul_add]
      iterate 4 rw [ih]
      rw [smul_add]
      congr 1 <;>  rw [add_comm_add]

instance : IsRightDistrib (GeometricAlgebra R xs) where
  add_mul k a b := by
    induction xs with
    | nil =>
      cases k; cases a; cases b
      change leaf _ = leaf _
      rw [add_mul]
    | cons x xs ih =>
      cases k with | node k₀ k₁ =>
      cases b with | node c d =>
      cases a with | node a b =>
      change node _ _ = node _ _; dsimp
      iterate 4 rw [ih]
      rw [smul_add]
      congr 1 <;>  rw [add_comm_add]

variable [IsComm R]

-- instance : IsSemigroup (GeometricAlgebra R xs) where
--   mul_assoc a b c := by
--     induction xs with
--     | nil =>
--       cases a; cases b; cases c
--       change leaf _ = leaf _
--       rw [mul_assoc]
--     | cons x xs ih  =>
--       cases c with | node e f =>
--       cases b with | node c d =>
--       cases a with | node a b =>
--       change node _ _ = node _ _; dsimp
--       iterate 2 rw [basis_mul_add]
--       iterate 4 rw [mul_add]
--       iterate 4 rw [add_mul]
--       iterate 6 rw [ih]
--       congr 1
--       · rw [add_assoc, add_assoc]; congr 1
--         rw [smul_add, ←add_assoc, smul_add, add_comm]
--         congr 1
--         · sorry
--         congr 1
--         · sorry
--         · congr 2
--           sorry
--       · sorry
