module

public import Math.Data.CauSeq.Completion
public import Math.Data.Finite.Algebra.Defs
public import Math.Algebra.Monoid.Char
public import Math.Algebra.Monoid.Order.Archimedean

import Math.Data.Nat.Factorial
import Math.Data.Finite.Algebra.GroupAction
import Math.Data.Finite.Algebra.GroupWithZero
import Math.Data.Finite.Algebra.Hom
import Math.Data.Finite.Algebra.Norm
import Math.Data.Finite.Algebra.Order
import Math.Data.Finite.Algebra.Semiring
import Math.Data.Finite.Algebra.Distrib
import Math.Data.RSqrtD.Char
import Math.Algebra.Semiring.Char
import Math.Algebra.Field.Defs.Lemmas
import Math.Algebra.Norm.Lemmas
import Math.Algebra.Group.Action.Defs.Basic
import Math.Algebra.Field.Order.Lemmas
import Math.Algebra.Algebra.Defs.Basic
import Math.Algebra.Semifield.Order.Archimedean

set_option linter.unusedSectionVars false in section

namespace Math.CauchySeq.Completion

variable
  {V 𝕂: Type*}
  [FieldOps V] [IsField V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulRealAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V]
  [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V] [IsLawfulSubInvNorm V 𝕂]
  [HasChar V 0] [HasChar 𝕂 0] [IsLawfulNormOne V 𝕂]
  [IsArchimedean 𝕂] [Max 𝕂] [IsSupSemilattice 𝕂]

@[expose] public def expApprox (q: V) (n: ℕ) : V :=
  ∑i: Fin n, q ^ i.val /? (Nat.cast i.val.fact: V)

def expError (q: V) (e n: ℕ) : V :=
  ∑i: Fin n, q ^ (e + i.val) /? (e + i.val).fact

theorem pow_sub_pow_le (a b: V) (M: 𝕂) (n: ℕ) : ‖a‖ ≤ M → ‖b‖ ≤ M → ‖a ^ n - b ^ n‖ ≤ n • M ^ (n - 1) * ‖a - b‖ := by
  intro ha hb; have := le_trans (nonneg_norm _) ha
  induction n with
  | zero => rw [pown_zero, pown_zero, sub_self, norm_zero, zero_nsmul, zero_mul]
  | succ n ih =>
    cases n with
    | zero =>
      simp [pown_one, one_nsmul, pown_zero, one_mul]
      rfl
    | succ n =>
    rw [pown_succ_left, pown_succ_left _ (n + 1)]
    rw (occs := [1]) [←add_sub_cancel a b]
    rw [add_sub_assoc, add_mul, sub_add,
      ←mul_sub, sub_eq_add_neg, neg_mul_left, neg_sub]
    apply le_trans; apply norm_add_le_add_norm
    apply le_trans; apply add_le_add
    apply norm_mul_le_mul_norm
    apply norm_mul_le_mul_norm
    apply le_trans; apply add_le_add
    · apply mul_le_mul_of_nonneg_left
      apply ih; apply nonneg_norm
    · change ‖a - b‖ * ‖b ^ _‖ ≤ ‖a - b‖ * M ^ (n + 1)
      rw [sub_eq_add_neg]
      apply mul_le_mul_of_nonneg_left
      apply le_trans
      apply norm_pown_le_pown_norm
      apply Nat.zero_lt_succ
      apply pown_le_pown_of_nonneg
      apply nonneg_norm; assumption
      apply nonneg_norm
    clear ih
    rw [←mul_assoc, mul_comm ‖a - b‖, ←add_mul]
    apply mul_le_mul_of_nonneg_right _ _ (nonneg_norm _)
    dsimp; rw [succ_nsmul _ (n + 1)]; apply add_le_add_right
    rw [pown_succ, nsmul_eq_natCast_mul, nsmul_eq_natCast_mul]
    rw [←mul_assoc _ (M^n), mul_comm]
    apply mul_le_mul_of_nonneg_left
    assumption; apply nonneg_mul
    exact nonneg_natCast (n + 1)
    exact nonneg_pown this n

theorem proof_1 (M: 𝕂) :
  ∑ x: Fin n, x.val • M ^ (x.val - 1) * (x.val.fact: 𝕂)⁻¹? =
  ∑ x: Fin (n - 1), M ^ x.val * (x.val.fact: 𝕂)⁻¹? := by
  cases n with
  | zero => rw [sum_zero, sum_zero]
  | succ n =>
    dsimp; rw [sum_succ]; dsimp; rw [zero_nsmul, zero_mul, zero_add]
    congr 1; ext i
    rw [nsmul_eq_mul_natCast, mul_assoc]
    congr
    conv => { arg 1; arg 2; arg 1; unfold Nat.fact; rw [natCast_mul] }
    rw [inv?_mul_inv?_rev', ←mul_assoc, mul_inv?_cancel, one_mul]
    apply mul_ne_zero
    apply natCast_ne_zero; nofun
    invert_tactic

theorem proof_2 (M: 𝕂) (k m: ℕ) (h: m ≤ k) :
  M ^ k /? ↑k.fact = M ^ m /? m.fact * ∏ i: Fin (k - m), M /? ↑(i.val + (m + 1): ℕ)~(by
    apply natCast_ne_zero; omega) := by
  simp [fact_eq_prod, pown_eq_prod]
  rw [prod_div?, ←mul_div?_comm,
    ←mul_div?_assoc]
  simp [prod_const]
  rw [←pown_add, div?_div?]
  congr; omega
  clear M
  rw [prod_natCast, ←natCast_mul]; congr
  rw [←fact_eq_prod, ←fact_eq_prod]
  induction k with
  | zero =>
    cases Nat.le_zero.mp h; simp
    rw [prod_zero, mul_one]
  | succ k ih =>
    rcases (Nat.lt_or_eq_of_le h).symm with h | h
    · subst m; clear ih  h
      rw [prod_eqv _ (Equiv.fin_cast (by omega): Fin 0 ≃ _), prod_zero, mul_one]
    · rw [Nat.fact_succ, ih (Nat.le_of_lt_succ h)]
      rw [mul_assoc]; congr
      rw [prod_eqv _ (Equiv.fin_cast (by omega): (Fin ((k - m) + 1) ≃ Fin (k + 1 - m)))]
      rw [prod_succ_last, mul_comm]; simp
      congr 1; omega

theorem proof_3 (M : 𝕂) (hM : 1 ≤ M) : ∃C, 0 < C ∧ ∀k: ℕ, M ^ k /? (Nat.fact k) ≤ C /? ((2: ℕ): 𝕂)^k := by
  have ⟨m, hm⟩ := exists_natCast_gt (2 • M ⊔ ((3: ℕ): 𝕂))
  replace hm₀ : 3 < m := by
    apply (natCast_lt_natCast _ _).mp (lt_of_le_of_lt _ hm)
    apply right_le_max
  replace hm : 2 • M < m := by
    apply lt_of_le_of_lt _ hm
    apply left_le_max
  have := le_trans (zero_le_one _) hM
  have : 0 < m := by
    match m with
    | 0 =>
      rw [natCast_zero] at hm
      exfalso; apply not_le_of_lt hm
      apply nonneg_nsmul; assumption
    | m + 1 => apply Nat.zero_lt_succ
  exists (2 • M) ^ m
  apply And.intro
  · apply pos_pown
    rw [nsmul_eq_natCast_mul]
    apply pos_mul_of_pos
    apply pos_natCast_succ
    exact lt_of_lt_of_le (zero_lt_one _) hM
  intro k
  have one_le_pown' (M: 𝕂) (hM: 1 ≤ M) (m: ℕ) : 1 ≤ M ^ m := by
    rw [←one_pown m]; apply pown_le_pown_of_nonneg
    apply zero_le_one; assumption
  have one_le_pown (m: ℕ) : 1 ≤ (2 • M) ^ m := by
    apply one_le_pown'; rw [two_nsmul, ←add_zero 1]
    apply add_le_add; assumption; exact le_trans (zero_le_one _) hM
  rcases (Nat.lt_or_ge 3 k).symm with h | h
  · match k with
    | 0 =>
      simp only [pown_zero, Nat.fact, natCast_one, div?_one]
      apply one_le_pown
    | 1 =>
      simp only [pown_one, Nat.fact, zero_add, one_mul, natCast_one, div?_one]
      apply le_of_mul_le_mul_of_pos_right
      apply zero_lt_two; rw [div?_mul_cancel]
      rw [←nsmul_eq_mul_natCast]
      match m with
      | m + 1 =>
        rw (occs := [1]) [←one_mul (2 • M), pown_succ]
        apply mul_le_mul_of_nonneg_right; apply one_le_pown
        apply nonneg_nsmul; assumption
    | 2 =>
      simp only [pown_succ, pown_zero, Nat.fact, zero_add, one_mul,
        ←natCast_mul, Nat.reduceAdd, Nat.reduceMul]
      apply le_of_mul_le_mul_of_pos_right
      show 0 < ((4: ℕ): 𝕂); exact pos_natCast_succ 3
      rw [div?_mul_cancel]
      rw [show (4: ℕ) = ((2: ℕ) * (2: ℕ): 𝕂) by rw [←natCast_mul]]
      rw [←mul_assoc, div?_mul_cancel]
      match m with
      | m + 2 =>
      rw [pown_succ_left, nsmul_eq_natCast_mul, mul_comm,
        ←mul_assoc]
      apply mul_le_mul_of_nonneg_left
      rw [←nsmul_eq_natCast_mul]
      apply flip le_trans
      apply pown_le_pown_of_nonneg (a := M)
      assumption
      rw [two_nsmul]; apply le_add_left
      assumption
      rw [pown_succ_left]
      rw (occs := [1]) [←mul_one M]
      apply mul_le_mul_of_nonneg_left
      apply one_le_pown'; assumption
      assumption; rw [←nsmul_eq_natCast_mul]
      apply nonneg_nsmul; assumption
    | 3 =>
      simp only [pown_succ, pown_zero, Nat.fact, zero_add, one_mul,
        ←natCast_mul, Nat.reduceAdd, Nat.reduceMul]
      apply le_of_mul_le_mul_of_pos_right
      show 0 < ((24: ℕ): 𝕂); exact pos_natCast_succ 23
      rw (occs := [1]) [show (24: ℕ) = ((6: ℕ) * (4: ℕ): 𝕂) by rw [←natCast_mul]]
      rw [show (24: ℕ) = ((8: ℕ) * (3: ℕ): 𝕂) by rw [←natCast_mul]]
      iterate 2 rw [←mul_assoc, div?_mul_cancel]
      match m with
      | m + 3 =>
      rw [pown_succ_left, pown_succ_left]
      rw [←mul_assoc]
      rw (occs := [1, 2]) [nsmul_eq_natCast_mul]
      rw [mul_comm_mul, mul_comm _ ((4: ℕ): 𝕂)]
      iterate 2 rw [mul_assoc ((2: ℕ) * (2: ℕ): 𝕂)]
      rw [←show (4: ℕ) = ((2: ℕ) * (2: ℕ): 𝕂) by rw [←natCast_mul]]
      apply mul_le_mul_of_nonneg_left _ _ (by
        show 0 ≤ ((4: ℕ): 𝕂)
        apply nonneg_natCast)
      rw [mul_assoc (M * M)]
      apply mul_le_mul_of_nonneg_left
      · rw [←nsmul_eq_mul_natCast, succ_nsmul_left]
        apply flip le_trans
        apply le_add_right
        apply nonneg_nsmul
        apply nonneg_pown
        apply nonneg_nsmul
        assumption
        rw (occs := [1]) [pown_succ, ←one_mul M]
        apply le_trans
        apply mul_le_mul_of_nonneg_right
        apply one_le_pown m; assumption
        apply mul_le_mul_of_nonneg_left
        rw [two_nsmul]; apply le_add_left; assumption
        apply nonneg_pown
        apply nonneg_nsmul
        assumption
      · apply nonneg_mul <;> assumption
  rcases (lt_connected m k).symm with h | h
  · replace h : k ≤ m := by rcases h with h | h; rw[h]; apply le_of_lt; assumption
    rw [div?_eq_mul_inv?, div?_eq_mul_inv?]
    apply le_trans
    apply mul_le_mul_of_nonneg_left
    change _ ≤ (((2: ℕ) ^ k)⁻¹?: 𝕂)
    apply inv?_le_inv?
    apply pos_pown; exact zero_lt_two
    rw [←natCast_pown]
    apply (natCast_le_natCast _ _).mpr
    apply Nat.two_pow_le_fact
    assumption
    refine nonneg_pown ?_ k
    assumption
    apply mul_le_mul_of_nonneg_right
    · rw [←Nat.sub_add_cancel h, pown_add, ←one_mul (M ^ k)]
      apply le_trans; apply mul_le_mul_of_nonneg_left
      · change M ^ k ≤ (2 • M) ^ k
        apply pown_le_pown_of_nonneg
        assumption
        rw (occs := [1]) [←add_zero M, two_nsmul]
        apply add_le_add_left; assumption
      · apply zero_le_one
      apply mul_le_mul_of_nonneg_right
      apply one_le_pown
      apply nonneg_pown
      apply nonneg_nsmul
      assumption
    · apply le_of_lt; apply pos_inv?
      rw [←natCast_pown]; apply pos_natCast
      exact Nat.two_pow_pos k
  · rw [show M ^ k /? k.fact =((2: ℕ)⁻¹?: 𝕂) ^ k * (2 • M) ^ m /? m.fact *
      ∏i: Fin (k - m), (2 • M) /? (i.val + (m + 1): ℕ)~(by apply natCast_ne_zero; nofun) from ?_]
    · rw [div?_eq_mul_inv? _ ((2: ℕ) ^ k: 𝕂),
        mul_div?_assoc, mul_assoc,
        mul_comm, inv?_pown]
      apply mul_le_mul_of_nonneg_right
      · rw [div?_eq_mul_inv?, mul_assoc]
        rw (occs := [2]) [←mul_one ((2 • M) ^ m)]
        apply mul_le_mul_of_nonneg_left _
        · apply nonneg_pown
          apply nonneg_nsmul
          assumption
        · apply mul_le_one₀
          · left; apply le_of_lt; apply pos_inv?
            apply pos_natCast
            apply Nat.fact_pos
          · rw [←one_inv?]; apply inv?_le_inv?
            apply zero_lt_one; rw [←natCast_one]
            apply (natCast_le_natCast _ _).mpr
            apply Nat.succ_le_of_lt
            apply Nat.fact_pos
          apply prod_le_one₀
          · intro i; apply le_of_lt
            apply pos_div?
            rw [nsmul_eq_mul_natCast]
            apply pos_mul_of_pos
            apply lt_of_lt_of_le _ hM
            apply zero_lt_one
            apply pos_natCast_succ
            apply pos_natCast_succ
          · intro i
            apply le_of_mul_le_mul_of_pos_right _ _ _ _
            rw [div?_mul_cancel, one_mul]
            · rw [Nat.add_succ, ←Nat.succ_add, natCast_add]
              apply flip le_trans; apply le_add_left
              apply nonneg_natCast
              apply le_of_lt; assumption
            · apply pos_natCast_succ
      · apply le_of_lt; apply pos_inv?
        rw [←natCast_pown]
        apply pos_natCast
        exact Nat.two_pow_pos k
    · simp [nsmul_eq_natCast_mul]
      conv => { arg 2; arg 2; arg 1; intro i; rw [mul_div?_assoc] }
      rw [←prod_pairwise, prod_const]; simp
      rw [mul_pown, ←mul_assoc, ←mul_div?_comm,
        mul_comm _ (((2: ℕ): 𝕂) ^ _), ←mul_assoc,
        mul_comm_mul, ←pown_add, Nat.sub_add_cancel (le_of_lt h),
        ←mul_assoc, ←mul_pown, mul_inv?_cancel, one_pown, one_mul]
      apply proof_2
      apply le_of_lt; assumption

theorem proof_4' (k: ℕ) : ∑i: Fin n, ((2: ℕ): 𝕂)⁻¹? ^ (i.val + k) < (2: ℕ) * ((2: ℕ): 𝕂)⁻¹? ^ k := by
  rw [←powz?_ofNat, inv?_powz?]
  conv => { rhs; lhs; rw [←powz?_one ((2: ℕ): 𝕂)] }
  rw [←powz?_add _ _ _ (by invert_tactic)]
  induction n generalizing k with
  | zero =>
    rw (occs := [1]) [sum_zero]
    apply pos_powz?
    apply pos_natCast_succ
  | succ n ih =>
    rw [sum_succ]
    dsimp; conv => { arg 1; arg 2; arg 1; intro i; rw [Nat.succ_add, ←Nat.add_succ] }
    rw [Nat.zero_add]
    apply lt_of_lt_of_le; apply add_lt_add_left
    apply ih
    rw [←powz?_ofNat, inv?_powz?]
    dsimp; conv => { lhs; rhs; arg 2; rw [←neg_add_neg_rev, ←add_assoc, add_neg_cancel, zero_add] }
    rw [←two_mul, powz?_add, powz?_one]
    invert_tactic
theorem proof_4 : ∑i: Fin n, ((2: ℕ): 𝕂)⁻¹? ^ i.val < (2: ℕ) := by
  conv => {
    arg 1; arg 1; intro i; rw [←add_zero i.val]
  }
  apply lt_of_lt_of_eq (proof_4' 0)
  rw [pown_zero, mul_one]

theorem congr_expApprox (a b: CauchySeq V 𝕂) (h: a ≈ b) : IsCauchyEq (fun i => expApprox (a i) i) (fun i => expApprox (b i) i) := by
  suffices ∀a b: CauchySeq V 𝕂, a ≈ b ->
    ∀ε: 𝕂, 0 < ε -> ∃k, ∀i j, k ≤ i -> i ≤ j ->
    ‖expApprox (a i) i - expApprox (b j) j‖ < ε by
    intro ε ε_pos
    have ⟨k₀, hk₀⟩ := this a b h ε ε_pos
    have ⟨k₁, hk₁⟩ := this b a (CauchySeq.symm h) ε ε_pos
    exists k₀ ⊔ k₁
    intro i j hi hj
    dsimp
    replace hk₀ := hk₀ i j (le_trans (left_le_max _ _) hi)
    replace hk₁ := hk₁ j i (le_trans (right_le_max _ _) hj)
    rcases le_total i j with h | h
    · apply hk₀; assumption
    · rw [norm_sub_comm]
      apply hk₁; assumption
  clear a b h
  intro a b h ε ε_pos
  have ⟨M, one_lt_M, hM⟩ : ∃M, 1 < M ∧ ∀i, ‖a i‖ ≤ M ∧ ‖b i‖ ≤ M := by
    have ⟨A, Apos, hA⟩ := a.bounded_with 1
    have ⟨B, Bpos, hB⟩ := b.bounded_with 1
    refine ⟨A ⊔ B, ?_, ?_⟩
    · apply lt_of_lt_of_le Apos
      apply left_le_max
    · intro i; apply And.intro
      apply le_trans; apply hA; apply left_le_max
      apply le_trans; apply hB; apply right_le_max
  have M_pos : 0 < M := lt_trans (zero_lt_one _) one_lt_M
  have ⟨C, C_pos, hC⟩ := proof_3 M (le_of_lt one_lt_M)
  let δ :=  ε /? (2: ℕ) /? (2 • C)~(by rw [nsmul_eq_mul_natCast]; invert_tactic)
  have δ_pos : 0 < δ := by
    apply pos_div?
    apply pos_div?_natCast
    assumption
    rw [nsmul_eq_natCast_mul]
    apply pos_mul_of_pos
    apply pos_natCast_succ
    assumption
  have : ∃k,
    (0 < k) ∧
    ((2 • C) /? (ε /? (2: ℕ)) ≤ ((2: ℕ): 𝕂) ^ k) ∧
    (∀i j, k ≤ i -> k ≤ j -> ‖a i - b j‖ < δ) := by
    have ⟨k₀, hk₀⟩ := h δ δ_pos
    have ⟨k₁, hk₁⟩ := exists_natCast_gt ((2 • C) /? (ε /? (2: ℕ)))
    refine ⟨k₀ ⊔ k₁ ⊔ 1, ?_, ?_, ?_⟩
    · apply lt_of_lt_of_le (zero_lt_one _)
      apply right_le_max
    · apply le_trans; apply le_of_lt hk₁
      rw [←natCast_pown]
      apply (natCast_le_natCast _ _).mpr
      apply le_trans
      show k₁ ≤ k₀ ⊔ k₁ ⊔ 1
      · apply flip le_trans
        apply left_le_max
        apply right_le_max
      · generalize k₀ ⊔ k₁ ⊔ 1 = x
        apply le_of_lt; exact Nat.lt_two_pow_self
    · intro i j hi hj
      apply hk₀
      apply le_trans _ hi
      rw [max_assoc]; apply left_le_max
      apply le_trans _ hj
      rw [max_assoc]; apply left_le_max
  obtain ⟨k, k_pos, h₀, hk⟩ := this
  have norm_natCast (n: ℕ) (hn : n ≠ 0) : ‖(n: V)⁻¹?‖ = (n: 𝕂)⁻¹? := by
    apply eq_inv?_of_mul
    rw [mul_comm]
    rw [←norm_of_nonneg (α := 𝕂) n, ←smul_norm,
      ←nsmul_one_eq_natCast, smul_assoc, one_smul,
      nsmul_eq_natCast_mul, mul_inv?_cancel, norm_one]
    apply nonneg_natCast
  exists k; intro i j hi hj
  replace hk := hk i j hi (le_trans hi hj); dsimp at *
  unfold expApprox
  rw [fin_sum_add_sum j i (j - i) (by rwa [Nat.add_comm, Nat.sub_add_cancel])]
  simp
  rw [sub_eq_add_neg, ←neg_add_neg, ←add_assoc,
    ←sub_eq_add_neg, ←sub_eq_add_neg]
  change ‖expApprox (a i) i - expApprox (b j) i - expError (b j) i (j - i)‖ < ε
  rw [sub_eq_add_neg]
  apply lt_of_le_of_lt
  apply norm_add_le_add_norm
  rw [norm_neg, sub_eq_add_neg, ←neg_one_zsmul (expApprox (b j) i),
    zsmul_eq_intCast_mul]
  rw [←half_add_half ε]
  rw [add_comm]; apply add_lt_add_of_le_of_lt
  · unfold expError
    apply le_trans; apply norm_sum_le_sum_norm
    apply le_trans; apply sum_le_sum
    intro x; change _ ≤ C * ((2: ℕ): 𝕂)⁻¹? ^ (i + x.val)
    · rw [div?_eq_mul_inv?]
      apply le_trans; apply norm_mul_le_mul_norm
      apply le_trans; apply mul_le_mul_of_nonneg_right
      apply norm_pown_le_pown_norm
      apply lt_of_lt_of_le; exact k_pos
      apply flip le_trans; apply le_add_right
      apply nonneg_natCast
      assumption
      apply nonneg_norm
      apply le_trans; apply mul_le_mul_of_nonneg_right
      apply pown_le_pown_of_nonneg
      apply nonneg_norm
      apply (hM _).right
      apply nonneg_norm
      rw [norm_natCast _ (by invert_tactic)]
      rw [←div?_eq_mul_inv?, inv?_pown, ←div?_eq_mul_inv?]
      apply hC
    rw [←mul_sum]
    conv => { arg 1; arg 2; arg 1; intro x; rw [pown_add] }
    rw [←mul_sum, ←mul_assoc]
    apply le_trans
    apply mul_le_mul_of_nonneg_left
    apply le_of_lt; apply proof_4
    apply nonneg_mul; apply le_of_lt; assumption
    rw [inv?_pown]; apply le_of_lt; apply pos_inv?
    rw [←natCast_pown]; apply pos_natCast
    exact Nat.two_pow_pos i
    rw [mul_comm, ←mul_assoc, ←nsmul_eq_natCast_mul]
    apply le_of_mul_le_mul_of_pos_right
    change 0 < ((2: ℕ): 𝕂) ^ i /? (ε /? (2: ℕ))
    apply pos_div?; rw [←natCast_pown]
    apply pos_natCast
    exact Nat.two_pow_pos i
    apply pos_div?; assumption; apply pos_natCast_succ
    rw [←mul_div?_assoc, mul_assoc, ←mul_pown, inv?_mul_cancel, one_pown, mul_one]
    rw [←mul_div?_assoc, mul_comm, mul_div?_assoc, div?_self, mul_one]
    apply le_trans h₀
    rw [←natCast_pown, ←natCast_pown]
    apply (natCast_le_natCast _ _).mpr
    refine Nat.pow_le_pow_right ?_ hi
    decide
  unfold expApprox
  rw [mul_sum, sum_pairwise]; conv => {
    arg 1; arg 1; arg 1; intro x
    rw [←zsmul_eq_intCast_mul, neg_one_zsmul, ←sub_eq_add_neg, ←sub_div?]
  }
  apply lt_of_le_of_lt
  apply norm_sum_le_sum_norm
  apply lt_of_le_of_lt
  apply sum_le_sum
  · intro x; change _ ≤ x.val • M ^ (x.val - 1) * ‖(a i - b j)‖ * (x.val.fact: 𝕂)⁻¹?
    rw [div?_eq_mul_inv?]
    apply le_trans; apply norm_mul_le_mul_norm
    rw [show ‖(x.val.fact: V)⁻¹?‖ = (x.val.fact: 𝕂)⁻¹? from ?_]
    apply mul_le_mul_of_nonneg_right
    apply pow_sub_pow_le (a i) (b j) M
    apply (hM _).left; apply (hM _).right
    · apply le_of_lt
      apply pos_inv?
      apply pos_natCast
      apply (natCast_lt_natCast _ _).mpr
      apply Nat.fact_pos
    · apply norm_natCast
      invert_tactic
  apply lt_of_le_of_lt
  apply sum_le_sum
  · intro x
    change _ ≤ x.val • M ^ (x.val - 1) * δ * (x.val.fact: 𝕂)⁻¹?
    apply mul_le_mul_of_nonneg_right
    apply mul_le_mul_of_nonneg_left; apply le_of_lt hk
    · apply nonneg_nsmul
      apply nonneg_pown
      apply le_of_lt; assumption
    · apply le_of_lt
      apply pos_inv?
      apply pos_natCast
      apply Nat.fact_pos
  conv => { arg 1; arg 1; intro x; rw [mul_comm _ δ, mul_assoc] }
  rw [←mul_sum, proof_1]; clear hk
  apply lt_of_le_of_lt
  apply mul_le_mul_of_nonneg_left
  apply sum_le_sum; intro i
  show _ ≤ C /? ((2: ℕ): 𝕂) ^ i.val
  rw [←div?_eq_mul_inv?]; apply hC
  apply le_of_lt; assumption
  conv => { arg 1; arg 2; arg 1; intro x; rw [div?_eq_mul_inv?, ←inv?_pown  _ _ (by
    apply ne_of_gt
    apply pos_natCast_succ)] }
  rw [←mul_sum, ←mul_assoc]
  apply lt_of_lt_of_le
  apply mul_lt_mul_of_pos_left
  apply proof_4
  apply pos_mul_of_pos <;> assumption
  rw [mul_assoc, ←nsmul_eq_mul_natCast]
  unfold δ
  rw [div?_mul_cancel]

public def exp (c: CauchySeq.Completion V 𝕂) : CauchySeq.Completion V 𝕂 :=
  c.lift (fun q => CauchySeq.Completion.mk {
    toSeq := _
    isCauchy := by apply congr_expApprox; rfl
  }) <| by
    intro a b h; apply CauchySeq.Completion.sound
    apply congr_expApprox; assumption

@[simp] public theorem mk_exp (c: CauchySeq V 𝕂) : exp (CauchySeq.Completion.mk c) = CauchySeq.Completion.mk {
  toSeq i := expApprox (c i) i
  isCauchy := by apply congr_expApprox; rfl
} := by rfl
