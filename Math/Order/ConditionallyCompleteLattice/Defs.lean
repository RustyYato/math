module

public import Math.Order.Set
public import Math.Order.Monotone

import Math.Data.Nat.Find

namespace Math

section Property

public class SupLatticeOps (α: Type*) extends SupSemilatticeOps α, SupSet α where
public class InfLatticeOps (α: Type*) extends InfSemilatticeOps α, InfSet α where
public class ConditionallyCompleteLatticeOps (α: Type*) extends LatticeOps α, SupLatticeOps α, InfLatticeOps α  where

public instance [SupSemilatticeOps α] [SupSet α] : SupLatticeOps α where
public instance [InfSemilatticeOps α] [InfSet α] : InfLatticeOps α where
public instance [SupSet α] [Max α] [InfSet α] [Min α] [LE α] [LT α] : ConditionallyCompleteLatticeOps α where

public class IsConditionalSupLattice (α: Type*) [SupLatticeOps α] extends IsSupSemilattice α where
  le_csSup (U: Set α) (hU: U.boundedAbove) : ⨆ U ∈ U.upperBounds
  csSup_le (U: Set α) (hU: U.Nonempty) : ⨆ U ∈ U.upperBounds.lowerBounds
public class IsConditionalInfLattice (α: Type*) [InfLatticeOps α] extends IsInfSemilattice α where
  csInf_le (U: Set α) (hU: U.boundedBelow) : ⨅ U ∈ U.lowerBounds
  le_csInf (U: Set α) (hU: U.Nonempty) : ⨅ U ∈ U.lowerBounds.upperBounds
public class IsConditionallyCompleteLattice (α: Type*) [ConditionallyCompleteLatticeOps α] extends
    IsConditionalSupLattice α, IsLawfulMax α,
    IsConditionalInfLattice α, IsLawfulMin α where

export IsConditionalSupLattice (le_csSup csSup_le)
export IsConditionalInfLattice (csInf_le le_csInf)

end Property

section Basic

public instance [InfLatticeOps α] [IsConditionalInfLattice α] : IsConditionalSupLattice αᵒᵖ where
  le_csSup := csInf_le (α := α)
  csSup_le := le_csInf (α := α)
public instance [SupLatticeOps α] [IsConditionalSupLattice α] : IsConditionalInfLattice αᵒᵖ where
  csInf_le := le_csSup (α := α)
  le_csInf := csSup_le (α := α)
public instance [ConditionallyCompleteLatticeOps α] [IsConditionallyCompleteLattice α] : IsConditionallyCompleteLattice αᵒᵖ where

end Basic

section SupLattice

public theorem csSup_isLUB [SupLatticeOps α] [IsConditionalSupLattice α] (U: Set α) (hU: U.Nonempty) (ub: U.boundedAbove) : U.isLUB (⨆ U) := by
  apply And.intro
  apply le_csSup
  assumption
  apply csSup_le
  assumption

end SupLattice

section InfLattice

public theorem csInf_isGLB [InfLatticeOps α] [IsConditionalInfLattice α] (U: Set α) (hU: U.Nonempty) (lb: U.boundedBelow) : U.isGLB (⨅ U) :=
  csSup_isLUB (α := αᵒᵖ) U hU lb

end InfLattice

end Math

noncomputable section

namespace Nat

open Math Classical.UniqueChoice

variable [LEM]

public def sSup (U: Set ℕ) : ℕ :=
  if hU:U.boundedAbove then
    Nat.findP ((Set.nonempty_spec _).mp hU)
  else
    0

public def sInf (U: Set ℕ) : ℕ :=
  sSup U.lowerBounds

public instance : Math.SupSet ℕ where
  sSup := sSup
public instance : Math.InfSet ℕ where
  sInf := sInf

theorem sSup_isLUB (U: Set ℕ) (ub: U.boundedAbove) : U.isLUB (⨆ U) := by
  show U.isLUB (sSup _)
  unfold sSup
  rw [dite_eq_left ub]
  apply And.intro
  apply Nat.findP_spec
  intro x hx
  apply not_lt.mp
  intro h
  apply Nat.of_lt_findP _ _ h
  assumption

instance : Math.IsConditionalSupLattice ℕ where
  le_csSup := by
    intro U hU r hr
    apply (sSup_isLUB U hU).left
    assumption
  csSup_le := by
    intro U hU r hr
    apply (sSup_isLUB U ⟨r, hr⟩).right
    assumption

public instance : Math.IsConditionallyCompleteLattice ℕ where
  le_csInf := by
    intro U hU r hr
    apply le_csSup
    obtain ⟨x, hx⟩ := hU
    exists x; intro y hy
    apply hy; assumption
    assumption
  csInf_le := by
    intro U hU r hr
    apply csSup_le
    assumption
    intro x hx
    apply hx; assumption

public instance : Math.IsLawfulInf ℕ where
  sInf_le U := by
    apply csInf_le
    exists 0; intro _ _; apply Nat.zero_le

end Nat

namespace Int

open Math Classical.UniqueChoice

variable [LEM]

theorem exists_sup (U: Set ℤ) (hU: U.Nonempty) (ub: U.boundedAbove) : ∃r, U.isLUB r := by
  obtain ⟨a, ha⟩ := hU
  obtain ⟨b, hb⟩ := ub
  have : a ≤ b := by apply hb; assumption
  rcases (lt_or_eq_of_le this).symm with h | h
  subst b; exists a; apply And.intro
  assumption; intro x hx; apply hx; assumption
  clear this
  have ex : ∃i: ℕ, a + i ∈ U.upperBounds := by
    exists (b - a).natAbs
    intro x hx
    apply le_trans; apply hb; assumption
    rw [Int.add_comm, Int.le_add_iff_sub_le]
    exact le_natAbs
  exists a + Nat.findP ex; apply And.intro
  apply Nat.findP_spec ex
  intro x hx
  apply Int.not_lt.mp
  intro h
  apply Nat.of_lt_findP ex (x - a).natAbs
  apply Int.ofNat_lt.mp
  rwa [Int.natAbs_of_nonneg, Int.sub_lt_iff, Int.add_comm]
  rw [←Int.add_le_iff_le_sub, Int.zero_add]
  apply hx; assumption
  intro y hy
  apply le_trans; apply hx; assumption
  rw [Int.add_comm, Int.le_add_iff_sub_le]
  exact le_natAbs
theorem exists_unique_sup (U: Set ℤ) (hU: U.Nonempty) (ub: U.boundedAbove) : exists_unique fun r => U.isLUB r := by
  obtain ⟨r, hr⟩ := exists_sup U hU ub
  exists r; apply And.intro hr
  intro x hx
  apply le_antisymm
  apply hr.right
  exact hx.left
  apply hx.right
  exact hr.left

public def sSup (U: Set ℤ) : ℤ :=
  if h:U.Nonempty ∧ U.boundedAbove then
    Classical.unique_choose (exists_unique_sup _ h.left h.right)
  else
    0

public def sInf (U: Set ℤ) : ℤ :=
  sSup U.lowerBounds

public instance : SupSet ℤ where
  sSup := sSup

public instance : InfSet ℤ where
  sInf := sInf

theorem sSup_isLUB (U: Set ℤ) (hU: U.Nonempty) (ub: U.boundedAbove) : U.isLUB (⨆ U) := by
  show U.isLUB (sSup _)
  unfold sSup
  rw [dite_eq_left ⟨hU, ub⟩]
  apply Classical.unique_choose_spec

instance : IsConditionalSupLattice ℤ where
  le_csSup := by
    intro U hU r hr
    apply (sSup_isLUB U ⟨r, hr⟩ hU).left
    assumption
  csSup_le := by
    intro U hU r hr
    apply (sSup_isLUB U hU ⟨r, hr⟩).right
    assumption

public instance : IsConditionallyCompleteLattice ℤ where
  le_csInf := by
    intro U hU r hr
    apply le_csSup
    obtain ⟨x, hx⟩ := hU
    exists x; intro y hy
    apply hy; assumption
    assumption
  csInf_le := by
    intro U hU r hr
    apply csSup_le
    assumption
    intro x hx
    apply hx; assumption

end Int
