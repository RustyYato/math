module

public import Math.Data.Poly.Defs
public import Math.Data.Finite.Defs

namespace Math.Poly

variable {P: Type u} [SemiringOps P] [IsSemiring P]

public abbrev Coeff (p: P[X]) : Type := { i: ℕ // p i ≠ 0 }

public instance [ExcludedMiddleEq P] {p: P[X]} : Finite (Coeff p) := by
  have : ∃list: List ℕ, list.Nodup ∧ ∀i, p i ≠ 0 ↔ i ∈ list := by
    induction p using Poly.list_add_induction with
    | zero =>
      exists []; apply And.intro
      apply List.nodup_nil
      intro i; apply Iff.intro nofun nofun
    | add ps p a hp ih =>
      rcases em (a = 0) with h | h
      · subst a
        simp [map_zero, add_zero]
        assumption
      · obtain ⟨as, nodup_as, has⟩ := ih
        exists p::as; apply And.intro
        · apply List.nodup_cons.mpr; apply And.intro
          intro p_in_as
          exact (has p).mpr p_in_as (hp _ (Nat.le_refl _))
          assumption
        · intro i ; apply Iff.intro
          · intro hi
            by_cases hp:p = i
            subst p; apply List.Mem.head
            apply List.Mem.tail; apply (has _).mp
            intro h; replace hi : ps i + monomial p a i ≠ 0 := hi
            rw [h, zero_add, apply_monomial, ite_eq_right (Ne.symm hp)] at hi
            contradiction
          · intro hi
            cases hi
            change ps p + monomial p a p ≠ 0
            simpa [hp, zero_add]
            change ps i + monomial p a i ≠ 0
            rw [apply_monomial, ite_eq_right, add_zero]
            apply (has i).mpr; assumption
            intro rfl; rename_i hi
            exact (has i).mpr hi (hp i (Nat.le_refl _))
  obtain ⟨cs, cs_nodup, cs_spec⟩ := this
  apply Finite.of_list (xs := (cs.pmap (β := p.Coeff) (P := fun i => p i ≠ 0) Subtype.mk <| fun i => (cs_spec _).mpr))
  intro a
  apply List.mem_pmap.mpr
  refine ⟨a, ?_, ?_⟩
  · apply (cs_spec _).mp
    exact a.property
  · rfl
