module

public import Math.Data.Real.Defs

import Math.Data.Real.Lattice
import Math.Algebra.Field.Order.Lemmas
import Math.Algebra.Field.Defs.Lemmas

import Math.Algebra.Semiring.Order.Archimedean
import Math.Data.Nonneg.Semifield

namespace Math

namespace Real

variable [LEM]

def sqrtSet (r: ℝ) : Set ℝ where
  Mem x := x ^ 2 ≤ r

theorem sqrtSet_nonempty (r: ℝ) (hr: 0 ≤ r) : (sqrtSet r).Nonempty := by
  exists 0

theorem sqrtSet_boundedAbove (r: ℝ) (hr: 0 ≤ r) : (sqrtSet r).boundedAbove := by
  exists 1 ⊔ r
  intro x hx; replace hx : x ^ 2 ≤ _ := hx
  rw [pown_two] at hx
  rcases (lt_or_eq_of_le hr).symm with rfl | hr
  · rw [max_eq_left (zero_le_one _)]
    rcases lt_connected x 0 with h | h | h
    · have := pos_mul_of_pos (-x) (-x)
      rw [←neg_zero, neg_lt_neg_iff] at this
      have := this h h
      rw [neg_zero, ←neg_mul_right, ←neg_mul_left, neg_neg] at this
      nomatch not_le_of_lt this hx
    · rw [h]; apply zero_le_one
    · have := pos_mul_of_pos x x h h
      nomatch not_le_of_lt this hx
  rcases le_total r 1 with h | h
  · rw [max_eq_left h]
    replace : x * x ≤ r := hx
    replace := le_trans this h
    rw [←not_lt]; intro one_lt_x
    have h₁ := mul_lt_mul_of_pos_left _ _ one_lt_x x (lt_of_le_of_lt (zero_le_one _) one_lt_x)
    rw [mul_one] at h₁
    exact lt_asymm (lt_of_lt_of_le h₁ this) one_lt_x
  · rw [max_eq_right h, ←not_lt]
    intro h₁
    have := mul_lt_mul_of_pos_right _ _ h₁ _ (lt_trans hr h₁)
    replace := lt_of_lt_of_le this hx
    rw (occs := [2]) [←mul_one r] at this
    replace := lt_of_mul_lt_mul_of_pos_left _ _ _ hr this
    exact not_le_of_lt (lt_trans h₁ this) h

public noncomputable def sqrt (r: ℝ) : ℝ := ⨆ (sqrtSet r)

public theorem nonneg_sqrt (r: ℝ) (hr: 0 ≤ r) : 0 ≤ sqrt r := by
  apply le_csSup
  exact sqrtSet_boundedAbove r hr
  assumption

public theorem sqrt_sq (r: ℝ) (hr: 0 ≤ r) : sqrt r ^ 2 = r := by
  rcases lt_connected ((sqrt r) ^ 2) r with h | h | h
  · exfalso
    have pos : 0 < r - sqrt r ^ 2 := by rwa [lt_sub_iff_add_lt, zero_add]
    have ⟨n, hn⟩ := exists_natCast_gt (((2: ℕ) * sqrt r + 1) /? (r - sqrt r ^ 2))
    have n_pos : 0 < (n: ℝ) := by
      apply lt_of_le_of_lt _ hn
      rw [div?_eq_mul_inv?]
      apply nonneg_mul
      apply nonneg_add
      apply nonneg_mul
      apply nonneg_natCast
      apply nonneg_sqrt _ hr
      apply zero_le_one
      apply le_of_lt
      apply pos_inv?
      assumption
    have lub := csSup_isLUB _ (sqrtSet_nonempty r hr) (sqrtSet_boundedAbove r hr)
    have : (sqrt r + (n: ℝ)⁻¹?) ^ 2 < r := ?_
    have : _ ≤ sqrt r := lub.left _ (le_of_lt this)
    rw [←not_lt] at this; apply this; clear this
    rw (occs := [1]) [←add_zero (sqrt r)]; apply add_lt_add_left
    apply pos_inv?
    assumption
    rw [add_sq]
    have := mul_lt_mul_of_pos_right _ _ hn _ pos
    rw [div?_mul_cancel] at this
    apply lt_of_mul_lt_mul_of_pos_right
    exact pos_mul_of_pos _ _ n_pos n_pos
    rw [add_mul, add_mul]; rw (occs := [2]) [pown_two]
    rw [inv?_mul_inv?_rev, inv?_mul_cancel, ←mul_assoc ((2: ℕ): ℝ), mul_comm_mul,
      inv?_mul_cancel, mul_one, add_assoc, add_comm,
      add_lt_iff_lt_sub, ←sub_mul]
    apply lt_of_le_of_lt
    apply add_le_add_left; change (1: ℝ) ≤ n
    apply (natCast_le_natCast _ _).mpr; apply Nat.succ_le_of_lt
    apply (natCast_lt_natCast (α := ℝ) _ _).mp
    assumption
    rw  (occs := [2]) [←one_mul (n: ℝ)]
    rw [←add_mul, ←mul_assoc]
    apply mul_lt_mul_of_pos_right _ _ _ _ n_pos
    rwa [mul_comm  _ (b := (n: ℝ))]
  · assumption
  · exfalso
    have pos : 0 < sqrt r ^ 2 - r := by rwa [lt_sub_iff_add_lt, zero_add]
    rcases (lt_or_eq_of_le hr).symm
    · subst r; clear pos
      suffices sqrt 0 = 0 by
        rw [this, zero_pown_succ] at h
        exact lt_irrefl h
      apply le_antisymm
      · apply csSup_le
        · exact sqrtSet_nonempty _ (le_refl _)
        · intro x hx
          rcases lt_connected x 0 with hx | hx | h
          apply le_of_lt; assumption
          apply le_of_eq; assumption
          have := mul_pos h h
          rw [←pown_two] at this
          nomatch not_le_of_lt this hx
      · apply le_csSup
        apply sqrtSet_boundedAbove; rfl
        change (_ ^ 2: ℝ) ≤ _
        rw [zero_pown_succ]
    clear hr; rename_i hr
    have lub : (sqrtSet r).isLUB (sqrt r) := csSup_isLUB _ (sqrtSet_nonempty r (le_of_lt hr)) (sqrtSet_boundedAbove r (le_of_lt hr))
    have sqrt_pos : 0 < sqrt r := by
      apply lt_of_le_of_ne; apply nonneg_sqrt
      exact le_of_lt hr
      symm; intro g
      rw [g, zero_pown_succ] at h
      exact lt_asymm h hr
    have ⟨n, hn⟩ := exists_natCast_gt (
      ((2: ℕ) * sqrt r) /? (sqrt r ^ 2 - r)
      ⊔ (sqrt r)⁻¹?
    )
    have hn₀ : (2: ℕ) * sqrt r /? (sqrt r ^ 2 - r) < n := by
      apply lt_of_le_of_lt _ hn
      apply left_le_max
    have hn₁ : (sqrt r)⁻¹? < n := by
      apply lt_of_le_of_lt _ hn
      apply right_le_max
    have n_pos : 0 < (n: ℝ) := by
      apply lt_trans _ hn₁
      apply pos_inv?
      assumption
    have : (n: ℝ)⁻¹? ≤ sqrt r := by
      rw [←inv?_inv? (sqrt r) (by invert_tactic)]
      apply inv?_le_inv?
      apply pos_inv?; assumption
      apply le_of_lt; assumption
    have : r < (sqrt r - (n: ℝ)⁻¹?) ^ 2 := ?_
    have := lub.right (sqrt r - (n: ℝ)⁻¹?) <| by
      intro x hx
      replace hx : x ^ 2 ≤ r := hx
      rw [←not_lt]; intro ha
      rw [←not_lt] at hx; apply hx
      apply lt_of_lt_of_le this
      rw [pown_two, pown_two]
      have : 0 ≤ sqrt r - (n: ℝ)⁻¹? := (by rwa [le_sub_iff_add_le, zero_add])
      apply le_trans
      apply mul_le_mul_of_nonneg_left; apply le_of_lt; assumption
      assumption
      apply mul_le_mul_of_nonneg_right; apply le_of_lt; assumption
      apply le_trans; assumption; apply le_of_lt; assumption
    rw [←not_lt] at this; apply this; clear this
    rw (occs := [2]) [←sub_zero (sqrt r)]; rw [sub_eq_add_neg, sub_eq_add_neg]
    apply add_lt_add_left
    apply neg_lt_neg
    apply pos_inv?
    assumption
    apply lt_of_lt_of_le
    show r < sqrt r ^ 2 - (2: ℕ) * sqrt r * ((n: ℕ): ℝ)⁻¹?
    rw [lt_sub_iff_add_lt, add_comm, add_lt_iff_lt_sub]
    apply lt_of_mul_lt_mul_of_pos_right
    show 0 < ((n: ℕ): ℝ) * (sqrt r ^ 2 - r)⁻¹?
    apply pos_mul_of_pos; assumption; apply pos_inv?; assumption
    rwa [mul_assoc, ←mul_assoc _ (n: ℝ), inv?_mul_cancel, one_mul,
      ←div?_eq_mul_inv?, mul_comm (n: ℝ), ←mul_assoc,
        mul_inv?_cancel, one_mul]
    rw [sub_sq, mul_assoc]
    apply le_add_right
    apply le_of_lt; apply pos_pown; apply pos_inv?; assumption

@[simp] public theorem sq_sqrt_of_nonneg (r: ℝ) (hr: 0 ≤ r) : sqrt (r ^ 2) = r := by
  apply le_antisymm
  · apply csSup_le
    apply sqrtSet_nonempty; apply nonneg_sq
    intro x hx
    replace hx : x ^ 2 ≤ r ^ 2 := hx
    apply le_trans; apply le_abs
    let a: Nonneg ℝ := {
      val := ‖x‖
      nonneg := nonneg_norm _
    }
    let b : Nonneg ℝ := {
        val := r
        nonneg := hr
    }
    have : a ≤ b := by
      apply (Nonneg.pown_strict_mono (α := ℝ) 2).le_iff_le.mp
      unfold a b; change ‖x‖ ^ 2 ≤ r ^ 2
      apply le_of_eq_of_le _ hx
      clear a b hx r hr
      rcases le_total 0 x with h | h
      rw [norm_of_nonneg _ h]
      rw [←norm_neg, norm_of_nonneg, neg_sq]
      rwa [←neg_zero, neg_le_neg_iff]
    assumption
  · let a: Nonneg ℝ := {
      val := r
      nonneg := hr
    }
    let b : Nonneg ℝ := {
        val := sqrt (r ^ 2)
        nonneg := nonneg_sqrt _ (nonneg_sq _)
    }
    show a ≤ b
    apply (Nonneg.pown_strict_mono (α := ℝ) 2).le_iff_le.mp
    show r ^ 2 ≤ (sqrt (r ^ 2)) ^ 2
    rw [sqrt_sq]
    apply nonneg_sq

@[simp] public theorem sq_sqrt (r: ℝ) : sqrt (r ^ 2) = ‖r‖ := by
  rw [show r^2 = ‖r‖^2 by
    rcases le_total 0 r with h | h
    rw [norm_of_nonneg _ h]
    rw [←norm_neg, norm_of_nonneg, neg_sq]
    rwa [←neg_zero, neg_le_neg_iff], sq_sqrt_of_nonneg]
  apply nonneg_norm

def sqrt_approx (q: ℚ) (hq: 0 < q) : ℕ -> { x: ℚ // 0 < x }
| 0 => ⟨q, hq⟩
| n + 1 =>
  let ⟨x, hx⟩ := sqrt_approx q hq n
  ⟨midpoint x (q /? x), by
    rcases lt_connected x (q /? x) with h | h | h
    exact lt_trans hx (lt_midpoint h)
    rwa [←h, midpoint_self]
    rw [midpoint_comm]
    refine lt_trans ?_ (lt_midpoint h)
    apply pos_div? <;> assumption⟩
unsafe def unsafeSqrtCauchy (s: CauchySeq ℚ ℚ) : CauchySeq ℚ ℚ where
  toSeq i :=
    if h:0 < s i then
      sqrt_approx (s i) h i
    else
      0
  isCauchy := lcProof

unsafe def unsafeSqrt [LEM] (r: ℝ) : ℝ :=
  r.toCauchy.lift (fun x => ⟨CauchySeq.Completion.mk (unsafeSqrtCauchy x)⟩) lcProof

attribute [implemented_by unsafeSqrt] sqrt

end Real
