module

public import Math.Data.Ordinal.Basic
public import Math.Order.ConditionallyCompleteLattice.Defs

namespace Math.Ordinal

noncomputable section
open Classical.UniqueChoice

variable [LEM]

public instance : InfSet Ordinal where
  sInf U :=
    if hU:U.Nonempty then
      Relation.min (· < ·) ((Set.nonempty_spec _).mp hU)
    else
      0

public theorem csInf_mem {U: Set Ordinal} (hU: U.Nonempty) : (⨅ U) ∈ U := by
  change (if _:_ then _ else _) ∈ _
  rw [dite_eq_left hU]
  apply Relation.min_spec

public instance : SupSet Ordinal where
  sSup U := ⨅ U.upperBounds

public instance : IsLawfulInf Ordinal where
  sInf_le U := by
    intro o hu
    change (if _:_ then _ else _) ≤ _
    have : U.Nonempty := ⟨_, hu⟩
    rw [dite_eq_left this]; apply not_lt.mp
    intro h; exact Relation.not_lt_min (α := Ordinal) (· < ·)
      (Set.nonempty_spec _ |>.mp this) _ hu h

instance : IsConditionalInfLattice Ordinal where
  csInf_le U _ := sInf_le U
  le_csInf U hU := by
    change (if _:_ then _ else _) ∈ _
    rw [dite_eq_left hU]
    intro x hx; apply hx
    exact Relation.min_spec (α := Ordinal) (· < ·)
      (Set.nonempty_spec _ |>.mp hU)

public instance : IsConditionallyCompleteLattice Ordinal where
  le_csSup U hU x hx := by
    apply le_csInf
    assumption
    intro y hy; apply hy
    assumption
  csSup_le U hU x hx := by
    apply csInf_le
    · exists ⊥; intro x hx
      apply bot_le
    · assumption
