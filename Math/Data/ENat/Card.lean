module

public import Math.Data.ENat.Defs
public import Math.Data.Finite.Defs
public import Math.Logic.UniqueChoice

namespace Math

namespace ENat

public theorem card_exists (α: Type*) [f: Finite α] : exists_unique fun n => Nonempty (Bijection (Fin n) α) := by
  induction f with
  | _ card bij =>
  exists card
  dsimp; apply And.intro ⟨bij⟩
  intro c ⟨f⟩
  exact (FiniteEncoder.noInv bij).card_eq (FiniteEncoder.noInv f)

public inductive Card (α: Type*) : ENat -> Prop where
| inf : Infinite α -> Card α ∞
| natCast (bij: Bijection (Fin n) α) : Card α n

public theorem enat_card_exists (α: Type*) [ExcludedMiddle (Finite α)] : exists_unique (P := Card α) := by
  rcases em (Finite α) with h | h
  · induction h with
    | intro n f =>
    exists n; apply And.intro
    apply Card.natCast
    assumption
    intro b hb; rcases hb with h | h
    exfalso; apply h.notFinite; exact ⟨_, by assumption⟩
    congr; apply FiniteEncoder.card_eq
    exact (.noInv f)
    exact (.noInv h)
  · exists ∞
    refine And.intro (.inf ⟨?_⟩) ?_
    assumption
    intro _ g; rcases g with g | g
    rfl; exfalso; apply h
    refine ⟨_, g⟩

public noncomputable def card (α: Type*) [ExcludedMiddle (Finite α)] : ENat :=
  Classical.unique_choose (enat_card_exists α)

public theorem card_eq_of_infinite (α: Type*) [inf: Infinite α] : card α = ∞ := by
  have h := Classical.unique_choose_spec (enat_card_exists α)
  revert h; generalize hX:Classical.unique_choose (enat_card_exists α) = X
  intro h; cases h
  assumption
  exfalso; apply inf.notFinite
  exact ⟨_, by assumption⟩

public theorem card_eq_of_finite (α: Type*) [Finite α] : ∃n: ℕ, card α = n ∧ Nonempty (Bijection (Fin n) α) := by
  have h := Classical.unique_choose_spec (enat_card_exists α)
  revert h; generalize hX:Classical.unique_choose (enat_card_exists α) = X
  intro h; cases h
  rename_i h; have := h.notFinite; contradiction
  exact ⟨_, hX, ⟨by assumption⟩⟩

public theorem card_eq_of_fintype (α: Type*) [Fintype α] : card α = Fintype.card α := by
  have ⟨n, hn, ⟨h⟩⟩ := card_eq_of_finite α
  rw [hn]; congr
  rename_i ft; obtain ⟨c, ft⟩ := ft
  show n = c
  induction ft using Squash.ind
  apply FiniteEncoder.card_eq
  exact .noInv h
  assumption

public theorem of_card_eq_inf (α: Type*) [ExcludedMiddle (Finite α)] : card α = ∞ -> Infinite α := by
  intro eq
  rcases em (Finite α) with h | h
  have ⟨n, h, _⟩ := card_eq_of_finite α
  nomatch h.symm.trans eq
  refine ⟨?_⟩
  assumption

public theorem of_card_eq_natCast (α: Type*) [ExcludedMiddle (Finite α)] : card α = (n: ℕ) -> Finite α := by
  intro eq
  rcases em (Finite α) with h | h
  assumption
  have h : Infinite α := ⟨h⟩
  nomatch (card_eq_of_infinite α).symm.trans eq

end ENat

namespace Nat

@[expose] public noncomputable def card (α: Type*) [f: Finite α] : ℕ :=
  match h:ENat.card α with
  | (n: ℕ) => n
  | .inf => nomatch (ENat.of_card_eq_inf _ h).notFinite f

public theorem exists_bijection (α: Type*) [Finite α] : Nonempty (Bijection (Fin (card α)) α) := by
  unfold card
  have ⟨n, hn, ⟨bij⟩⟩ := ENat.card_eq_of_finite α
  split <;> rename_i h
  rw [hn] at h
  cases h; exact ⟨bij⟩
  rw [hn] at h; contradiction

end Nat
