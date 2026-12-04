module

public import Math.Order.Set
public import Math.Order.Monotone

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
