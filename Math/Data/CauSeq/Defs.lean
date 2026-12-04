module

public import Math.Algebra.Norm.Defs
public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Semiring.Order.Defs
public import Math.Algebra.Module.Defs.Basic
public import Math.Algebra.Group.Action.Defs.Basic

import Math.Algebra.Norm.Lemmas
import Math.Algebra.Module.Ring
import Math.Algebra.Field.Defs.Lemmas
import Math.Algebra.Field.Order.Lemmas

namespace Math

@[expose] public def Eventually (P: ℕ -> Prop) : Prop :=
  ∃k, ∀i, k ≤ i -> P i
@[expose] public def Eventually₂ (P: ℕ -> ℕ -> Prop) : Prop :=
  ∃k, ∀i j, k ≤ i -> k ≤ j -> P i j

public theorem Eventually.merge (h: Eventually P) (g: Eventually Q) :
  Eventually fun i => P i ∧ Q i := by
  obtain ⟨k₀, h₀⟩ := h
  obtain ⟨k₁, h₁⟩ := g
  exists k₀ ⊔ k₁
  intro i hi
  apply And.intro
  apply h₀; apply le_trans _ hi; apply left_le_max
  apply h₁; apply le_trans _ hi; apply right_le_max

public theorem Eventually.to₂ (h: Eventually P) : Eventually₂ fun i _ => P i := by
  obtain ⟨k, h⟩ := h
  exists k; intros; apply h; assumption

public theorem Eventually₂.merge (h: Eventually₂ P) (g: Eventually₂ Q) :
  Eventually₂ fun i j => P i j ∧ Q i j := by
  obtain ⟨k₀, h₀⟩ := h
  obtain ⟨k₁, h₁⟩ := g
  exists k₀ ⊔ k₁
  intro i j hi hj
  apply And.intro
  apply h₀; apply le_trans _ hi; apply left_le_max
  apply le_trans _ hj; apply left_le_max
  apply h₁; apply le_trans _ hi; apply right_le_max
  apply le_trans _ hj; apply right_le_max

public theorem Eventually₂.bound (h: Eventually₂ P) (n: ℕ) :
  ∃k, n ≤ k ∧ ∀i j, k ≤ i -> k ≤ j -> P i j := by
  obtain ⟨k, h⟩ := h
  exists k ⊔ n
  apply And.intro
  apply right_le_max
  intro i j hi hj
  apply h
  apply le_trans _ hi; apply left_le_max
  apply le_trans _ hj; apply left_le_max

@[expose] public def IsCauchyEq
  [AddGroupOps V] [IsAddGroup V] [IsAddComm V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V] [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V]
  (f g: ℕ -> V) : Prop := ∀ε: 𝕂, 0 < ε -> Eventually₂ fun i j => ‖f i - g j‖ < ε

@[ext] public structure CauchySeq
  (V 𝕂: Type*)
  [AddGroupOps V] [IsAddGroup V] [IsAddComm V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V] [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V] where
  toSeq: ℕ -> V
  isCauchy: IsCauchyEq toSeq toSeq

namespace CauchySeq

section

variable
  {V 𝕂: Type*}
  [AddGroupOps V] [IsAddGroup V] [IsAddComm V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V] [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V]

public abbrev toFun : CauchySeq V 𝕂 -> ℕ -> V := toSeq
public instance : Funlike (CauchySeq V 𝕂) ℕ V where

public theorem IsCauchy (a: CauchySeq V 𝕂): IsCauchyEq a a := a.isCauchy

public instance instSetoid : Setoid (CauchySeq V 𝕂) where
  r a b := IsCauchyEq a b
  iseqv := {
    refl := isCauchy
    symm {a b} h := by
      intro ε ε_pos
      have ⟨k, hk⟩ := h ε ε_pos
      exists k; intro i j hi hj
      rw [norm_sub_comm]
      apply hk <;> assumption
    trans {a b c} ab bc := by
      intro ε ε_pos
      have hb := b.IsCauchy _ (pos_half ε_pos)
      replace ab := ab _ (pos_half (pos_half ε_pos))
      replace bc := bc _ (pos_half (pos_half ε_pos))
      have ⟨k, hk⟩ := ab.merge (bc.merge hb)
      exists k; intro i j hi hj
      replace ⟨ab, bc, hb⟩ := hk i j hi hj; clear hk
      rw [←half_add_half ε,
        ←add_zero (a i), ←neg_add_cancel (b j),
        ←add_zero (-b j + b j), ←neg_add_cancel (b i),
        ←add_assoc (a i), ←add_assoc (a i),
        add_assoc (_ + _), ←add_assoc (b j),
        add_sub_assoc, add_sub_assoc]
      rw [←add_assoc (_ + _), ←sub_eq_add_neg, ←sub_eq_add_neg]
      rw (occs := [1]) [←half_add_half (ε /? (2: ℕ))]
      rw [add_right_comm]
      apply lt_of_le_of_lt
      apply norm_add_le_add_norm
      apply add_lt_add
      apply lt_of_le_of_lt
      apply norm_add_le_add_norm
      apply add_lt_add
      assumption
      assumption
      rwa [norm_sub_comm]
  }

@[refl] public theorem refl (a: CauchySeq V 𝕂) : a ≈ a := instSetoid.refl _
@[symm] public theorem symm {a b: CauchySeq V 𝕂} : a ≈ b -> b ≈ a := instSetoid.symm
public theorem trans {a b: CauchySeq V 𝕂} : a ≈ b -> b ≈ c -> a ≈ c := instSetoid.trans

public theorem congr_eq (f: CauchySeq V 𝕂) (g: ℕ -> V) (h: Eventually fun i => f i = g i) : IsCauchyEq f g := by
  intro ε ε_pos
  have ⟨k, hk⟩ := (f.IsCauchy ε ε_pos).merge h.to₂
  exists k; intro i j hi hj
  replace ⟨hk, h⟩ := hk j i hj hi
  rwa [←h, norm_sub_comm]

@[expose] public def copy (a: CauchySeq V 𝕂) (s: ℕ -> V) (h: ∀i, a i = s i) : CauchySeq V 𝕂 where
  toSeq := s
  isCauchy ε ε_pos := by
    have ⟨k, hk⟩ := a.IsCauchy ε ε_pos
    exists k; intro i j hi hj
    replace hk := hk i j hi hj
    dsimp at hk; rwa [←h, ←h]

public theorem bounded (c: CauchySeq V 𝕂) : ∃B, ∀i, ‖c i‖ ≤ B := by
  have ⟨k, hk⟩ := c.IsCauchy 1 (zero_lt_one _)
  have : ∃B: 𝕂, ∀i ≤ k, ‖c i‖ ≤ B := by
    clear hk
    induction k with
    | zero =>
      exists ‖c 0‖
      intro i hi; cases Nat.le_zero.mp hi
      rfl
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      rcases le_total B ‖c (k + 1)‖ with h | h
      exists ‖c (k + 1)‖; intro i hi
      rcases Nat.le_or_eq_of_le_succ hi with hi | hi
      apply le_trans (hB _ hi)
      assumption
      rw [hi]
      exists B
      intro i hi
      rcases Nat.le_or_eq_of_le_succ hi with hi | hi
      apply hB i hi
      rwa [hi]
  obtain ⟨B, hB⟩ := this
  dsimp at hk
  exists B + 1
  intro i
  rcases Nat.lt_or_ge k i with hi | hi
  · apply le_trans
    show ‖c i‖ ≤ ‖c k‖ + ‖c i - c k‖
    apply flip le_trans
    apply norm_add_le_add_norm
    rw [add_comm, sub_add_cancel]
    apply add_le_add
    apply hB; rfl
    apply le_of_lt; apply hk
    apply le_of_lt; assumption
    rfl
  · apply le_trans
    apply hB; assumption
    apply le_add_right
    apply zero_le_one

public theorem bounded_with (c: CauchySeq V 𝕂) (lb: 𝕂) : ∃B, lb < B ∧ ∀i, ‖c i‖ ≤ B := by
  obtain ⟨B, hB⟩ := c.bounded
  rcases em (lb < B) with h | h
  exists B; rw [not_lt] at h
  exists lb + 1
  apply And.intro
  rw (occs := [1]) [←add_zero lb]; apply add_lt_add_left; exact zero_lt_one _
  intro i; apply le_trans (hB _)
  apply le_trans h
  apply le_add_right
  exact zero_le_one _

@[expose] public def const (v: V) : CauchySeq V 𝕂 where
  toSeq _ := v
  isCauchy _ pos := by exists 0; intros; dsimp; rwa [sub_self, norm_zero]

public instance : Zero (CauchySeq V 𝕂) where
  zero := const 0

public theorem congr_add {a b c d: CauchySeq V 𝕂} (ac: a ≈ c) (bd: b ≈ d) :
  IsCauchyEq (fun i => a i + b i) (fun i => c i + d i) := by
  intro ε ε_pos
  have ha := ac _ (pos_half ε_pos)
  have hb := bd _ (pos_half ε_pos)
  obtain ⟨k, hk⟩ := ha.merge hb
  exists k; intro i j hi ji
  replace ⟨ha, hb⟩ := hk i j hi ji; clear hk
  dsimp
  rw [sub_eq_add_neg, ←neg_add_neg, add_comm_add,
    ←sub_eq_add_neg, ←sub_eq_add_neg]
  apply lt_of_le_of_lt
  apply norm_add_le_add_norm
  rw [←half_add_half ε]
  apply add_lt_add
  assumption
  assumption

public instance : Add (CauchySeq V 𝕂) where
  add a b := {
    toSeq i := a i + b i
    isCauchy := by apply congr_add; rfl; rfl
  }

@[simp] public theorem apply_add (a b: CauchySeq V 𝕂) (i: ℕ) : (a + b) i = a i + b i := rfl

public theorem congr_smul {a b: CauchySeq V 𝕂} (k: 𝕂) (ab: a ≈ b) :
  IsCauchyEq (fun i => k • a i) (fun i => k • b i) := by
  intro ε ε_pos
  rcases em (k = 0) with rfl | h
  · exists 0; intros; dsimp; rwa [zero_smul, zero_smul, sub_self, norm_zero]
  · dsimp
    have norm_r_pos := norm_pos.mpr h
    have ⟨c, hc⟩ := ab (ε /? ‖k‖) (pos_div? ε_pos norm_r_pos)
    exists c; intro i j hi hj
    replace hc := hc i j hi hj; dsimp at hc
    rw [←smul_sub, smul_norm]
    rw [←div?_mul_cancel ε _ (norm_ne_zero_of_ne_zero h), mul_comm]
    apply mul_lt_mul_of_pos_right
    assumption
    assumption

public instance : SMul 𝕂 (CauchySeq V 𝕂) where
  smul k a := {
    toSeq i := k • a i
    isCauchy := by apply congr_smul; rfl
  }

@[simp] public theorem apply_smul (k: 𝕂) (a: CauchySeq V 𝕂) (i: ℕ) : (k • a) i = k • a i := rfl

public instance [SMul R V] [SMul R 𝕂] [IsScalarTower R 𝕂 V] : SMul R (CauchySeq V 𝕂) where
  smul n a := ((n • (1: 𝕂)) • a).copy (fun i => n • a i) <| by
    intro i; dsimp; rw [smul_assoc, one_smul]

@[simp] public theorem apply_smul' [SMul R V] [SMul R 𝕂] [IsScalarTower R 𝕂 V] (r: R) (a: CauchySeq V 𝕂) (i: ℕ) : (r • a) i = r • a i := rfl

public instance [SMul R V] [SMul R 𝕂] [IsScalarTower R 𝕂 V] : IsScalarTower R 𝕂 (CauchySeq V 𝕂) where
  smul_assoc r k a := by ext i; apply smul_assoc

public instance : Neg (CauchySeq V 𝕂) where
  neg a := (-1 • a).copy (fun i => -a i) <| by
    intro i; simp [neg_one_zsmul]

@[simp] public theorem apply_neg (a: CauchySeq V 𝕂) (i: ℕ) : (-a) i = -a i := rfl

public instance : Sub (CauchySeq V 𝕂) where
  sub a b := (a + -b).copy (fun i => a i - b i) <| by
    intro i; simp [sub_eq_add_neg]

@[simp] public theorem apply_sub (a b: CauchySeq V 𝕂) (i: ℕ) : (a - b) i = a i - b i := rfl

public instance : IsAddComm (CauchySeq V 𝕂) where
  add_comm _ _ := by ext; apply add_comm
public instance (priority := 2000) : AddGroupOps (CauchySeq V 𝕂) := inferInstance
public instance : IsAddGroup (CauchySeq V 𝕂) where
  add_assoc _ _ _ := by ext i; apply add_assoc
  add_zero _ := by ext i; apply add_zero
  zero_add _ := by ext i; apply zero_add
  zero_nsmul _ := by ext i; apply zero_nsmul
  succ_nsmul _ _ := by ext i; apply succ_nsmul
  sub_eq_add_neg _ _ := by ext i; apply sub_eq_add_neg
  ofNat_zsmul _ _ := by ext i; apply ofNat_zsmul
  negSucc_zsmul _ _ := by ext i; apply negSucc_zsmul
  neg_add_cancel _ := by ext i; apply neg_add_cancel

public instance
  [SemiringOps R] [IsSemiring R]
  [SMul R V] [SMul R 𝕂] [IsScalarTower R 𝕂 V]
  [IsModule R V] :
  IsModule R (CauchySeq V 𝕂) where
  one_smul _ := by ext; apply one_smul
  mul_smul _ _ _ := by ext; apply mul_smul
  smul_add _ _ _ := by ext; apply smul_add
  add_smul _ _ _ := by ext; apply add_smul
  zero_smul _ := by ext; apply zero_smul
  smul_zero _ := by ext; apply smul_zero

public theorem congr_neg {a b: CauchySeq V 𝕂} (ab: a ≈ b) : -a ≈ -b := by
  rw [←one_smul (R := 𝕂) a, ←one_smul (R := 𝕂) b, ←neg_smul, ←neg_smul]
  apply congr_smul
  assumption

variable [IsLawfulRealAbsoluteValue 𝕂]

public theorem congr_norm {a b: CauchySeq V 𝕂} (ab: a ≈ b) :
  IsCauchyEq (fun i => ‖a i‖) (fun i => ‖b i‖) := by
  intro ε ε_pos; dsimp
  obtain ⟨k, hk⟩ := ab _ ε_pos
  exists k; intro i j hi hj
  replace hk := hk i j hi hj; dsimp at *
  apply lt_of_le_of_lt _ hk
  have v₀ := norm_add_le_add_norm (a i - b j) (b j)
  have v₁ := norm_add_le_add_norm (b j - a i) (a i)
  replace v₀ := le_add_iff_sub_le.mp v₀
  replace v₁ := le_add_iff_sub_le.mp v₁
  rw [sub_add_cancel] at v₀ v₁
  rw [norm_sub_comm] at v₁
  apply norm_le
  rwa [neg_sub]
  assumption

public instance : Norm (CauchySeq V 𝕂) (CauchySeq 𝕂 𝕂) where
  norm a := {
    toSeq i := ‖a i‖
    isCauchy := by apply congr_norm; rfl
  }

@[simp] public theorem apply_norm (a: CauchySeq V 𝕂) (i: ℕ) : ‖a‖ i = ‖a i‖ := rfl

end

section

variable
  {V 𝕂: Type*}
  [RingOps V] [IsRing V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V]
  [IsLawfulSubMulNorm V 𝕂] [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V]

public theorem congr_smul' (a c: CauchySeq 𝕂 𝕂) (b d: CauchySeq V 𝕂) (ac: a ≈ c) (bd: b ≈ d) :
  IsCauchyEq (fun i => a i • b i) (fun i => c i • d i) := by
  intro ε ε_pos
  have ⟨A, A_pos, hA⟩ := a.bounded_with 0
  have ⟨D, D_pos, hD⟩ := d.bounded_with 0
  let ε₀ := ε /? (2: ℕ) /? D
  let ε₁ := ε /? (2: ℕ) /? A
  have ε₀_pos : 0 < ε₀ := by
    apply pos_div?
    apply pos_half
    assumption
    assumption
  have ε₁_pos : 0 < ε₁ := by
    apply pos_div?
    apply pos_half
    assumption
    assumption

  replace ⟨k, hk⟩ := (ac _ ε₀_pos).merge (bd _ ε₁_pos)
  exists k; intro i j hi hj; dsimp
  replace ⟨ac, bd⟩ := hk  i j hi hj; clear hk
  rw [←add_zero (a i • _),
    ←neg_add_cancel (a i • d j), ←smul_neg,
    ←add_assoc, add_sub_assoc, ←smul_add, ←sub_smul,
    ←sub_eq_add_neg, ←half_add_half ε]
  apply lt_of_le_of_lt
  apply norm_add_le_add_norm
  apply add_lt_add
  · rw [smul_norm]
    apply lt_of_le_of_lt
    apply mul_le_mul_of_nonneg_right
    apply hA
    apply nonneg_norm
    apply lt_of_mul_lt_mul_of_pos_left
    exact pos_inv? _ A_pos
    rw [←mul_assoc, inv?_mul_cancel, one_mul, mul_comm _, ←div?_eq_mul_inv?]
    assumption
  · rw [smul_norm]
    apply lt_of_le_of_lt
    apply mul_le_mul_of_nonneg_left
    apply hD
    apply nonneg_norm
    apply lt_of_mul_lt_mul_of_pos_right
    exact pos_inv? _ D_pos
    rw [mul_assoc, mul_inv?_cancel, mul_one, ←div?_eq_mul_inv?]
    assumption

public instance : SMul (CauchySeq 𝕂 𝕂) (CauchySeq V 𝕂) where
  smul a b := {
    toSeq i := a i • b i
    isCauchy := by apply congr_smul' <;> rfl
  }

public theorem congr_mul (a b c d: CauchySeq V 𝕂) (ac: a ≈ c) (bd: b ≈ d) :
  IsCauchyEq (fun i => a i * b i) (fun i => c i * d i) := by
  intro ε ε_pos
  have ⟨A, A_pos, hA⟩ := a.bounded_with 0
  have ⟨D, D_pos, hD⟩ := d.bounded_with 0
  let ε₀ := ε /? (2: ℕ) /? D
  let ε₁ := ε /? (2: ℕ) /? A
  have ε₀_pos : 0 < ε₀ := by
    apply pos_div?
    apply pos_half
    assumption
    assumption
  have ε₁_pos : 0 < ε₁ := by
    apply pos_div?
    apply pos_half
    assumption
    assumption

  replace ⟨k, hk⟩ := (ac _ ε₀_pos).merge (bd _ ε₁_pos)
  exists k; intro i j hi hj; dsimp
  replace ⟨ac, bd⟩ := hk  i j hi hj; clear hk
  rw [←add_zero (a i * _),
    ←neg_add_cancel (a i * d j), neg_mul_right,
    ←add_assoc, add_sub_assoc, ←mul_add, ←sub_mul,
    ←sub_eq_add_neg, ←half_add_half ε]
  apply lt_of_le_of_lt
  apply norm_add_le_add_norm
  apply add_lt_add
  · apply lt_of_le_of_lt
    apply norm_mul_le_mul_norm
    apply lt_of_le_of_lt
    apply mul_le_mul_of_nonneg_right
    apply hA
    apply nonneg_norm
    apply lt_of_mul_lt_mul_of_pos_left
    exact pos_inv? _ A_pos
    rw [←mul_assoc, inv?_mul_cancel, one_mul, mul_comm _, ←div?_eq_mul_inv?]
    assumption
  · apply lt_of_le_of_lt
    apply norm_mul_le_mul_norm
    apply lt_of_le_of_lt
    apply mul_le_mul_of_nonneg_left
    apply hD
    apply nonneg_norm
    apply lt_of_mul_lt_mul_of_pos_right
    exact pos_inv? _ D_pos
    rw [mul_assoc, mul_inv?_cancel, mul_one, ←div?_eq_mul_inv?]
    assumption

public instance : One (CauchySeq V 𝕂) where
  one := const 1
public instance : NatCast (CauchySeq V 𝕂) where
  natCast n := const n
public instance : IntCast (CauchySeq V 𝕂) where
  intCast n := const n

public instance : Mul (CauchySeq V 𝕂) where
  mul a b := {
    toSeq i := a i * b i
    isCauchy := by apply congr_mul <;> rfl
  }

@[simp] public theorem apply_mul (a b: CauchySeq V 𝕂) (i: ℕ) : (a * b) i = a i * b i := rfl

public instance : IsLawfulOne (CauchySeq V 𝕂) where
  mul_one _ := by ext; apply mul_one
  one_mul _ := by ext; apply one_mul
public instance : IsSemigroup (CauchySeq V 𝕂) where
  mul_assoc _ _ _ := by ext; apply mul_assoc

@[instance_reducible]
public def __pown : Pow (CauchySeq V 𝕂) ℕ := DefaultPowN.instPowNat

public instance : Pow (CauchySeq V 𝕂) ℕ where
  pow a n := (__pown.pow a n).copy (fun i => a i ^ n) <| by
    intro i
    induction n with
    | zero => show 1 = _; rw [pown_zero]
    | succ n ih =>
      show __pown.pow a n i * a i = _
      rw [pown_succ]; congr

@[simp] public theorem apply_pown (a: CauchySeq V 𝕂) (n i: ℕ) : (a ^ n) i = a i ^ n := rfl

public instance [IsComm V] : IsComm (CauchySeq V 𝕂) where
  mul_comm _ _ := by ext; apply mul_comm
public instance : IsRing (CauchySeq V 𝕂) where
  mul_add _ _ _ := by ext; apply mul_add
  add_mul _ _ _ := by ext; apply add_mul
  mul_zero _ := by ext; apply mul_zero
  zero_mul _ := by ext; apply zero_mul
  natCast_zero := by ext; apply natCast_zero
  natCast_succ _ := by ext; apply natCast_succ
  pown_zero _ := by ext; apply pown_zero
  pown_succ _ _ := by ext; apply pown_succ
  intCast_ofNat _ := by ext; apply intCast_ofNat
  intCast_negSucc _ := by ext; apply intCast_negSucc

end

section

variable
  {𝕂: Type*}
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulRealAbsoluteValue 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂]

def IsPos (c: CauchySeq 𝕂 𝕂) : Prop := ∃B: 𝕂, 0 < B ∧ Eventually fun i => B ≤ c i

theorem IsPos.add {a b: CauchySeq 𝕂 𝕂} : a.IsPos -> b.IsPos -> (a + b).IsPos := by
  intro ⟨A, A_pos, hA⟩ ⟨B, B_pos, hB⟩
  have ⟨k, hk⟩ := hA.merge hB
  exists A + B
  apply And.intro
  apply pos_add <;> assumption
  exists k; intro i hi
  obtain ⟨hA, hB⟩ := hk i hi
  apply add_le_add <;> assumption

theorem IsPos.mul {a b: CauchySeq 𝕂 𝕂} : a.IsPos -> b.IsPos -> (a * b).IsPos := by
  intro ⟨A, A_pos, hA⟩ ⟨B, B_pos, hB⟩
  have ⟨k, hk⟩ := hA.merge hB
  exists A * B
  apply And.intro
  apply pos_mul_of_pos <;> assumption
  exists k; intro i hi
  obtain ⟨hA, hB⟩ := hk i hi
  apply le_trans
  apply mul_le_mul_of_nonneg_left; assumption; apply le_of_lt; assumption
  apply mul_le_mul_of_nonneg_right; assumption
  apply le_trans; apply le_of_lt; assumption; assumption

theorem IsPos.connected [LEM] (a: CauchySeq 𝕂 𝕂) : (-a).IsPos ∨ a ≈ 0 ∨ a.IsPos := by
  rcases (em ‖a‖.IsPos).symm with h | h
  · right; left
    replace h := not_exists.mp h
    dsimp only [apply_norm, not_exists, Eventually] at h
    intro ε pos
    have ⟨k, hk⟩ := a.IsCauchy _ (pos_half pos)
    replace h := not_and.mp (h _) (pos_half pos)
    replace h := not_exists.mp h k
    replace ⟨l, hl⟩ := LEM.not_forall.mp h
    replace ⟨hl, h⟩ := LEM.not_imp.mp hl
    replace h := not_le.mp h
    exists k; intro i j hi hj
    change ‖a i - 0‖ < ε; rw [sub_zero]
    rw [←sub_add_cancel (b := a l) (a i)]
    apply lt_of_le_of_lt
    apply norm_add_le_add_norm
    rw [←half_add_half ε]
    apply add_lt_add
    apply hk
    assumption
    assumption
    assumption
  · suffices (-a).IsPos ∨ a.IsPos by rcases this with h | h; left; assumption; right; right; assumption
    obtain ⟨B, B_pos, h⟩ := h
    have ⟨k, hk⟩ := h.to₂.merge <| a.IsCauchy _ (pos_half B_pos)
    dsimp at hk
    rcases le_total 0 (a k) with h | h
    · right; exists B; apply And.intro
      exact B_pos
      exists k; intro i hi
      replace ⟨h₁, h₀⟩ := hk _ _ (le_refl _) hi; clear h₀
      replace ⟨h₀, hk⟩ := hk _ _ hi (le_refl _)
      replace h₀ : B ≤ ‖a i‖ := h₀
      rw [norm_of_nonneg] at h₀; assumption
      rw [norm_of_nonneg _ h] at h₁
      rw [←half_add_half B] at h₁
      have := sub_le_sub h₁ (le_of_lt hk)
      rw [add_sub_assoc, sub_self, add_zero] at this
      apply le_trans (le_of_lt (pos_half B_pos))
      apply le_trans this
      rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
      rw [norm_sub_comm]
      apply le_abs
    · left; exists B; apply And.intro
      exact B_pos
      exists k; intro i hi
      replace ⟨h₁, h₀⟩ := hk _ _ (le_refl _) hi; clear h₀
      replace ⟨h₀, hk⟩ := hk _ _ hi (le_refl _)
      replace h₀ : B ≤ ‖a i‖ := h₀
      rw [←norm_neg, norm_of_nonneg] at h₀; assumption
      rw [←neg_le_neg_iff, neg_zero] at h
      rw [←norm_neg, norm_of_nonneg _ h] at h₁
      rw [←half_add_half B] at h₁
      have := sub_le_sub h₁ (le_of_lt hk)
      rw [add_sub_assoc, sub_self, add_zero] at this
      apply le_trans (le_of_lt (pos_half B_pos))
      apply le_trans this
      rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
      rw [sub_eq_add_neg, neg_neg, add_comm, ←sub_eq_add_neg]
      apply le_abs

theorem IsPos.not_zero : ¬IsPos (0: CauchySeq 𝕂 𝕂) := by
  intro ⟨B, B_pos, k, hk⟩
  replace hk := hk k (le_refl _)
  exact not_lt_of_le hk B_pos

theorem congr_is_pos {a b: CauchySeq 𝕂 𝕂} (ab: a ≈ b) (ha: IsPos a) : IsPos b := by
  obtain ⟨B, B_pos, hB⟩ := ha
  replace ⟨k, hB⟩ := hB.to₂.merge (ab _ (pos_half B_pos))
  exists B /? (2: ℕ); apply And.intro (pos_half B_pos)
  exists k; intro i hi
  replace ⟨hB, ab⟩ := hB k i (le_refl _) hi
  rw [←half_add_half B] at hB
  have := sub_le_sub hB (le_of_lt ab)
  rw [add_sub_assoc, sub_self, add_zero] at this
  apply le_trans this
  rw [sub_le_iff_le_add, add_comm, ←sub_le_iff_le_add]
  apply le_abs

public def lt (a b: CauchySeq 𝕂 𝕂) : Prop := IsPos (b - a)
public def le (a b: CauchySeq 𝕂 𝕂) : Prop := a ≈ b ∨ lt a b

public instance : LE (CauchySeq 𝕂 𝕂) where
  le := le
public instance : LT (CauchySeq 𝕂 𝕂) where
  lt := lt

public theorem congr_lt {a b c d: CauchySeq 𝕂 𝕂} (ac: a ≈ c) (bd: b ≈ d) (ab: a < b) : c < d := by
  replace ab : IsPos _ := ab
  change IsPos _
  apply congr_is_pos
  show b - a ≈ _; rw [sub_eq_add_neg, sub_eq_add_neg,
    ←one_smul (R := 𝕂) a,
    ←one_smul (R := 𝕂) c,
    ←neg_smul, ←neg_smul,
   ]
  apply congr_add; assumption
  apply congr_smul
  assumption
  assumption

public theorem congr_le {a b c d: CauchySeq 𝕂 𝕂} (ac: a ≈ c) (bd: b ≈ d) (ab: a ≤ b) : c ≤ d := by
  replace ab : _ ∨ a < b := ab
  show _ ∨ c < d
  rcases ab with ab | ab
  left; apply trans (symm ac)
  apply trans ab; assumption
  right; apply congr_lt
  assumption
  assumption
  assumption

public protected theorem lt_connected [LEM] (a b: CauchySeq 𝕂 𝕂) : a < b ∨ a ≈ b ∨ b < a := by
  show IsPos (b - a) ∨ _ ∨ IsPos (a - b)
  rw [←neg_sub]
  rcases IsPos.connected (a - b) with h | h | h
  · left; assumption
  · right; left
    have : (a - b) + b ≈ 0 + b := congr_add h b.IsCauchy
    rwa [sub_add_cancel, zero_add] at this
  · right; right; assumption
public protected theorem le_refl {a b: CauchySeq 𝕂 𝕂} (h: a ≈ b) : a ≤ b := by
  change _ ∨ _
  left; assumption
public protected theorem le_trans {a b c: CauchySeq 𝕂 𝕂} (h: a ≤ b) (g: b ≤ c) : a ≤ c := by
  change _ ∨ _
  replace h : _ ∨ _ := h
  replace g : _ ∨ _ := g
  rcases h with h | h
  <;> rcases g with g | g
  left; exact trans h g
  right; apply congr_lt; symm; assumption; rfl; assumption
  right; apply congr_lt; rfl; assumption; assumption
  right
  show IsPos _
  rw [←add_zero c, ←neg_add_cancel b,
    ←add_assoc, add_sub_assoc, ←sub_eq_add_neg]
  apply IsPos.add <;> assumption
public protected theorem antisymm {a b: CauchySeq 𝕂 𝕂} (ha: a ≤ b) (hb: b ≤ a) : a ≈ b := by
  rcases ha with ha | ha
  assumption
  rcases hb with hb | hb
  symm; assumption
  have := IsPos.add ha hb
  rw [←neg_sub, neg_add_cancel] at this
  nomatch IsPos.not_zero this
public protected theorem lt_iff_le_and_not_ge {a b: CauchySeq 𝕂 𝕂} : a < b ↔ a ≤ b ∧ ¬b ≤ a := by
  apply Iff.intro
  · intro h; apply And.intro
    right; assumption
    intro g; rcases g with g | g
    have : IsPos _ := congr_lt (by rfl) g h
    rw [sub_self] at this
    exact IsPos.not_zero this
    have := IsPos.add g h
    rw [←neg_sub, neg_add_cancel] at this
    exact IsPos.not_zero this
  · intro ⟨h, g⟩
    rcases h with h | h
    nomatch g (.inl (symm h))
    assumption

public instance (priority := low) : IsLawfulSubMulNorm 𝕂 𝕂 := inferInstance

public protected theorem zero_lt_one : (0: CauchySeq 𝕂 𝕂) < (1: CauchySeq 𝕂 𝕂) := by
  exists (2: ℕ)⁻¹?;
  apply And.intro
  apply pos_inv?
  exact pos_natCast 1
  exists 0; intro  _ _;
  dsimp
  show ((2: ℕ)⁻¹?: 𝕂) ≤ (1 - 0: 𝕂)
  rw [sub_zero, ←one_inv?]
  apply inv?_le_inv?
  apply zero_lt_one
  rw [←natCast_one]
  refine (natCast_le_natCast 1 2).mpr ?_
  decide

public theorem pos_iff {a: CauchySeq 𝕂 𝕂} : 0 < a ↔ ∃B, 0 < B ∧ Eventually fun i => B ≤ a i := by
  show IsPos (a - 0) ↔ _
  rw [sub_zero]; rfl

public protected theorem lt_iff_pos_sub {a b: CauchySeq 𝕂 𝕂} : a < b ↔ 0 < b - a := by
  show IsPos _ ↔ IsPos _
  rw [sub_zero]
public protected theorem le_iff_eq_or_lt {a b: CauchySeq 𝕂 𝕂} : a ≤ b ↔ a ≈ b ∨ a < b := by rfl
public protected theorem le_iff_nonnneg_sub {a b: CauchySeq 𝕂 𝕂} : a ≤ b ↔ 0 ≤ b - a := by
  apply Iff.intro
  · intro h; rcases h with h | h
    · left; have : b + -b ≈ b + -a := congr_add (refl b) (congr_neg (symm h))
      rwa [add_neg_cancel, ←sub_eq_add_neg] at this
    · right;
      show 0 < b - a
      rwa [←CauchySeq.lt_iff_pos_sub]
  · intro h; rcases h with h | h
    · have : a + 0 ≈ a + (b - a) := congr_add (refl a) h
      left; rwa [←add_sub_assoc, add_sub_cancel, add_zero] at this
    · right; change a < b
      rwa [CauchySeq.lt_iff_pos_sub]
public protected theorem pos_add {a b: CauchySeq 𝕂 𝕂} : 0 < a -> 0 < b -> 0 < a + b := by
  show IsPos _ -> IsPos _ -> IsPos _
  iterate 3 rw [sub_zero]
  apply IsPos.add
public protected theorem pos_mul {a b: CauchySeq 𝕂 𝕂} : 0 < a -> 0 < b -> 0 < a * b := by
  show IsPos _ -> IsPos _ -> IsPos _
  iterate 3 rw [sub_zero]
  apply IsPos.mul

public protected theorem pointwise_le [LEM] {a b: CauchySeq 𝕂 𝕂} (a_le_b: ∀i, a i ≤ b i) : a ≤ b := by
  rcases CauchySeq.lt_connected b a with h | h | h
  · exfalso; replace h : IsPos (a - b) := h
    obtain ⟨B, B_pos, k, hk⟩ := h
    dsimp at hk
    replace hk := hk k (le_refl _)
    replace hk := lt_of_lt_of_le B_pos hk
    rw [lt_sub_iff_add_lt, zero_add] at hk
    exact not_lt_of_le (a_le_b _) hk
  · left; symm; assumption
  · right; assumption

end

section

variable
  {V 𝕂: Type*}
  [RingOps V] [IsRing V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulRealAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V]
  [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V]

public instance [LEM] [IsLawfulSubMulNorm V 𝕂] : IsLawfulSubMulNorm (CauchySeq V 𝕂) (CauchySeq 𝕂 𝕂) where
  nonneg_norm a := by
    apply CauchySeq.pointwise_le
    intro i; apply nonneg_norm
  smul_norm k a := by ext; apply smul_norm
  norm_add_le_add_norm a b := by
    apply CauchySeq.pointwise_le
    intro i; apply norm_add_le_add_norm
  norm_mul_le_mul_norm a b := by
    apply CauchySeq.pointwise_le
    intro i; apply norm_mul_le_mul_norm

public theorem CauchySeq.norm_eq_zero_iff {a: CauchySeq V 𝕂} : ‖a‖ ≈ 0 ↔ a ≈ 0 := by
  apply Iff.intro
  · intro h
    intro ε pos
    replace ⟨k, h⟩ := h _ pos
    exists k; intro i j hi hj
    replace h : ‖‖a i‖ - 0‖ < ε := h i j hi hj
    show ‖a i - 0‖ < _
    rw [sub_zero]; rwa [sub_zero, abs_norm] at h
  · intro h
    apply CauchySeq.trans
    show ‖a‖ ≈ ‖(0: CauchySeq V 𝕂)‖
    apply congr_norm h
    intro ε pos; exists 0; intro i j hi hj
    show ‖‖(0: V)‖ - 0‖ < ε
    rwa [norm_zero, sub_zero, norm_zero]

public theorem CauchySeq.norm_eq_of_nonneg {a: CauchySeq 𝕂 𝕂} (ha: 0 ≤ a) : ‖a‖ ≈ a := by
  rw [CauchySeq.le_iff_eq_or_lt] at ha
  rcases ha with ha | ha
  apply trans _ ha
  replace ha := symm ha
  apply norm_eq_zero_iff.mpr
  assumption
  replace : IsPos (a - 0) := ha
  rw [sub_zero] at this
  obtain ⟨B, B_pos, k, hk⟩ := this
  intro ε ε_pos; dsimp at hk
  have ⟨k', k_le_k', hk'⟩ := (a.IsCauchy ε ε_pos).bound k
  exists k'; intro i j hi hj
  replace hk' := hk' i j hi hj
  change ‖‖a i‖ - a j‖ < ε
  rwa [norm_of_nonneg (a i)]
  apply le_trans (le_of_lt B_pos)
  apply hk
  apply le_trans k_le_k'
  assumption

end
section

variable
  {V 𝕂: Type*} [LEM]
  [FieldOps V] [IsField V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulRealAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V]
  [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V] [DecidableEq V]
  [IsLawfulSubMulNorm V 𝕂] [IsLawfulSubInvNorm V 𝕂]

public def safe_inv (a: ℕ -> V) (i: ℕ) : V :=
  if h:a i = 0 then 0 else (a i)⁻¹?

public theorem congr_inv (a b: CauchySeq V 𝕂) (h: a ≈ b) (ha: ¬a ≈ 0) :
  IsCauchyEq (safe_inv a) (safe_inv b) := by
  rcases nonneg_norm a with h | norm_a_pos
  · nomatch ha <| CauchySeq.norm_eq_zero_iff.mp (symm h)
  replace norm_a_pos : 0 < ‖a‖ := norm_a_pos
  have norm_b_pos := congr_lt (d := ‖b‖) (refl _) (congr_norm h) norm_a_pos
  replace norm_a_pos : IsPos _ := norm_a_pos
  replace norm_b_pos : IsPos _ := norm_b_pos
  rw [sub_zero] at norm_a_pos norm_b_pos
  obtain ⟨A, A_pos, hA⟩ := norm_a_pos
  obtain ⟨B, B_pos, hB⟩ := norm_b_pos
  have ⟨K, K_pos, hK⟩ := norm_inv_le_const (α := V)
  have ⟨n, hn⟩ := hA.merge hB; dsimp at hn
  intro ε ε_pos
  have : 0 < A * B := by
    apply pos_mul_of_pos
    assumption
    assumption
  have ⟨k, n_le_k, hk⟩ := (h (ε * ((A * B) * K⁻¹? ^ (2))) (by
    apply pos_mul_of_pos
    assumption
    apply pos_mul_of_pos
    assumption
    erw [pown_two]
    apply pos_mul_of_pos
    iterate 2
      apply pos_inv?
      assumption)).bound n
  exists k; intro i j hi hj
  replace ⟨ha, x⟩ := hn i (le_trans n_le_k hi); clear x
  replace ⟨x, hb⟩ := hn j (le_trans n_le_k hj); clear x
  unfold safe_inv
  rw [dite_eq_right (by
    intro g
    rw [g, norm_zero] at ha
    exact not_lt_of_le ha A_pos), dite_eq_right (by
    intro g
    rw [g, norm_zero] at hb
    exact not_lt_of_le hb B_pos)]
  rw [←one_div?, ←one_div?, div?_sub_div?, one_mul, one_mul]
  rw [div?_eq_mul_inv?]
  apply lt_of_le_of_lt
  apply norm_mul_le_mul_norm
  have norma_ne_zero : ‖a i‖ ≠ 0 := by
    intro h; rw [h] at ha
    exact not_lt_of_le ha A_pos
  have normb_ne_zero : ‖b j‖ ≠ 0 := by
    intro h; rw [h] at hb
    exact not_lt_of_le hb B_pos
  have _ : a i ≠ 0 := by
    intro h; apply norma_ne_zero
    rw [h, norm_zero]
  have _ : b j ≠ 0 := by
    intro h; apply normb_ne_zero
    rw [h, norm_zero]
  have : A * B ≤ ‖a i‖ * ‖b j‖ := by
    apply le_trans
    apply mul_le_mul_of_nonneg_left
    assumption; apply le_of_lt; assumption
    apply mul_le_mul_of_nonneg_right
    assumption; apply nonneg_norm
  rw [←mul_one ε, ←mul_inv?_cancel (A * B * K⁻¹? ^ 2) (by invert_tactic), ←mul_assoc ε]
  rw [norm_sub_comm]
  apply lt_of_lt_of_le
  apply mul_lt_mul_of_pos_right
  apply hk; assumption; assumption
  · apply norm_pos.mpr
    invert_tactic
  apply mul_le_mul_of_nonneg_left
  · rw (occs := [2]) [inv?_mul_inv?']
    conv in (_ ^ 2) => {
      rw [←powz?_negSucc (a := K) _ (by invert_tactic)]
    }
    rw [←powz?_neg _ _ (by invert_tactic)]
    conv in (-Int.negSucc _) => { rw [Int.neg_negSucc] }
    rw [powz?_ofNat]
    show _ ≤ _ * K ^ 2
    apply le_of_mul_le_mul_of_pos_left
    show _ < A * B; apply pos_mul_of_pos <;> assumption
    rw [←mul_assoc, mul_inv?_cancel, one_mul]
    apply le_trans; apply mul_le_mul_of_nonneg_right
    exact this; apply nonneg_norm
    rw [inv?_mul_inv?_rev' _ _ (by invert_tactic)]
    apply le_trans; apply mul_le_mul_of_nonneg_left
    apply norm_mul_le_mul_norm
    apply nonneg_mul <;> (apply le_trans _ (by assumption); apply le_of_lt; assumption)
    rw [←mul_assoc, mul_comm, mul_assoc, ←mul_assoc _ ‖a i‖, mul_comm _ ‖a i‖, pown_two]
    apply le_trans; apply mul_le_mul_of_nonneg_left
    · apply hK; rw [mul_inv?_cancel]
    · apply nonneg_mul
      apply nonneg_norm
      apply nonneg_norm
    apply mul_le_mul_of_nonneg_right
    · apply hK; rw[ mul_inv?_cancel]
    · apply le_of_lt; assumption
  apply le_of_lt
  apply pos_mul_of_pos
  assumption
  apply pos_mul_of_pos
  assumption
  rw [pown_two]
  apply pos_mul_of_pos
  all_goals
  apply pos_inv?
  assumption

public instance : CheckedInv (CauchySeq V 𝕂) (fun a => ¬a ≈ 0) where
  checked_inv a ha := {
    toSeq := safe_inv a
    isCauchy := by apply congr_inv; rfl; assumption
  }

public protected theorem inv?_mul_cancel (a: CauchySeq V 𝕂) (ha: ¬a ≈ 0) : a⁻¹? * a ≈ 1 := by
  rcases nonneg_norm a with h | norm_a_pos
  · nomatch ha <| CauchySeq.norm_eq_zero_iff.mp (symm h)
  replace norm_a_pos : 0 < ‖a‖ := norm_a_pos
  replace norm_a_pos : IsPos _ := norm_a_pos
  rw [sub_zero] at norm_a_pos
  obtain ⟨A, A_pos, k, hk⟩ := norm_a_pos
  apply congr_eq
  exists k; intro i hi
  replace hk := hk i hi; dsimp at hk
  show safe_inv a i * a i = 1
  unfold safe_inv; rw [dite_eq_right (by
    intro h; rw [h, norm_zero] at hk
    exact not_lt_of_le hk A_pos), inv?_mul_cancel]

end
