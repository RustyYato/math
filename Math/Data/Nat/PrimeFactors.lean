module

public import Math.Data.Nat.Prime
public import Math.Data.FreeMonoid.Basic
public import Math.Data.DFinsupp.Defs

namespace Math

public structure PrimeFactors where
  factors: List (ℕ × ℕ)
  factors_prime : ∀p ∈ factors, IsPrime p.1
  factors_sorted : factors.Pairwise (fun a b => a.1 < b.1)

namespace PrimeFactors

public instance : One PrimeFactors where
  one := {
    factors := []
    factors_prime := nofun
    factors_sorted := List.Pairwise.nil
  }

section
variable
  {motive: List (ℕ × ℕ) -> List (ℕ × ℕ) -> Sort u}
  (nil_left: ∀bs, motive [] bs)
  (nil_right: ∀a as, motive (a::as) [])
  (cons_lt: ∀a b as bs, a.fst < b.fst -> motive as (b::bs) -> motive (a::as) (b::bs))
  (cons_eq: ∀a b as bs, a.fst = b.fst -> motive as bs -> motive (a::as) (b::bs))
  (cons_gt: ∀a b as bs, b.fst < a.fst -> motive (a::as) bs -> motive (a::as) (b::bs))

@[expose, reducible] public def merge_factors_rec.go
  (fuel: ℕ)
  (as bs: List (ℕ × ℕ))
  (hfuel: as.length + bs.length < fuel) :
  motive as bs :=
  match fuel with
  | 0 => nomatch hfuel
  | fuel + 1 =>
  match as, bs with
  | [], _ => nil_left _
  | _::_, [] => nil_right _ _
  | a::as, b::bs =>
      if hlt:a.1 < b.1 then
        cons_lt _ _ _ _ hlt <| go fuel _ _ (by
          apply Nat.lt_of_lt_of_le _ (Nat.le_of_lt_succ hfuel)
          apply Nat.add_lt_add_right
          apply Nat.lt_succ_self)
      else if hgt:b.1 < a.1 then
        cons_gt _ _ _ _ hgt <| go fuel _ _ (by
          apply Nat.lt_of_lt_of_le _ (Nat.le_of_lt_succ hfuel)
          apply Nat.add_lt_add_left
          apply Nat.lt_succ_self)
      else
        cons_eq _ _ _ _ (by
          apply Nat.le_antisymm
          apply Nat.not_lt.mp; assumption
          apply Nat.not_lt.mp; assumption) <| go fuel _ _ (by
          apply Nat.lt_of_lt_of_le _ (Nat.le_of_lt_succ hfuel)
          apply Nat.add_lt_add
          apply Nat.lt_succ_self
          apply Nat.lt_succ_self)

public theorem merge_factors_rec.fuel_irr
  (fuel₀ fuel₁: ℕ)
  (as bs: List (ℕ × ℕ))
  (hfuel₀: as.length + bs.length < fuel₀)
  (hfuel₁: as.length + bs.length < fuel₁) :
  merge_factors_rec.go
    nil_left nil_right
    cons_lt cons_eq
    cons_gt fuel₀
    as bs hfuel₀ =
  merge_factors_rec.go
    nil_left nil_right
    cons_lt cons_eq
    cons_gt fuel₁
    as bs hfuel₁
   := by
   induction fuel₀ generalizing fuel₁ as bs with
   | zero => contradiction
   | succ fuel₀ ih =>
   cases fuel₁ with
   | zero => contradiction
   | succ fuel₁ =>
   cases as with
   | nil => rfl
   | cons a as =>
   cases bs with
   | nil => rfl
   | cons b bs =>
   unfold go; dsimp
   split; congr 1; apply ih
   split; congr 1; apply ih
   congr 1; apply ih

@[expose] public def merge_factors_rec (as bs: List (ℕ × ℕ)) : motive as bs :=
  merge_factors_rec.go
    nil_left nil_right
    cons_lt cons_eq
    cons_gt (as.length + bs.length + 1)
    as bs (Nat.lt_succ_self _)

@[simp] public theorem merge_factors_rec.go_eq :
  merge_factors_rec.go
    nil_left nil_right
    cons_lt cons_eq
    cons_gt fuel as bs hfuel =
  merge_factors_rec
    nil_left nil_right
    cons_lt cons_eq
    cons_gt as bs := by
  unfold merge_factors_rec; apply fuel_irr

end

@[expose] public def merge_factors : List (ℕ × ℕ) -> List (ℕ × ℕ) -> List (ℕ × ℕ) :=
  merge_factors_rec id List.cons (fun a _ _ _ _ ih => a::ih) (fun a b _ _ _ ih => (a.1, a.2 + b.2)::ih) (fun _ b _ _ _ ih => b::ih)

@[simp] public theorem merge_factors_nil_left : merge_factors [] as = as := rfl
@[simp] public theorem merge_factors_nil_right : merge_factors as [] = as := by cases as <;> rfl
public theorem merge_factors_cons_lt (h: a.1 < b.1): merge_factors (a::as) (b::bs) = a::merge_factors as (b::bs) := by
  conv => { lhs; unfold merge_factors merge_factors_rec merge_factors_rec.go }
  dsimp; rw [ite_eq_left h]; congr 1
  apply merge_factors_rec.go_eq
public theorem merge_factors_cons_gt (h: b.1 < a.1): merge_factors (a::as) (b::bs) = b::merge_factors (a::as) bs := by
  conv => { lhs; unfold merge_factors merge_factors_rec merge_factors_rec.go }
  dsimp; rw [ite_eq_right, ite_eq_left h]; congr 1
  apply Nat.lt_asymm; assumption
public theorem merge_factors_cons_eq (h: a.1 = b.1): merge_factors (a::as) (b::bs) = (a.1, a.2 + b.2)::merge_factors as bs := by
  conv => { lhs; unfold merge_factors merge_factors_rec merge_factors_rec.go }
  dsimp; rw [ite_eq_right, ite_eq_right]; congr 1
  apply merge_factors_rec.go_eq
  rw [h]; apply Nat.lt_irrefl
  rw [h]; apply Nat.lt_irrefl

theorem of_mem_merge_factors
  : ∀{x}, x ∈ merge_factors as bs -> ∃v, (x.fst, v) ∈ as ∨ (x.fst, v) ∈ bs := by
  intro x hx
  induction as, bs using merge_factors_rec with
  | nil_left => exists x.snd; right; assumption
  | nil_right => exists x.snd; left; assumption
  | cons_lt a b as bs h ih =>
    rw [merge_factors_cons_lt h] at hx
    rcases hx with _ | ⟨_, hx⟩
    exists x.snd; left; left
    obtain ⟨v, hv⟩ := ih hx
    exists v
    rcases hv with hv | hv
    left; right; assumption
    right; assumption
  | cons_gt a b as bs h ih =>
    rw [merge_factors_cons_gt h] at hx
    rcases hx with _ | ⟨_, hx⟩
    exists x.snd; right; left
    obtain ⟨v, hv⟩ := ih hx
    exists v
    rcases hv with hv | hv
    left; assumption
    right; right; assumption
  | cons_eq a b as bs h ih =>
    rw [merge_factors_cons_eq h] at hx
    rcases hx with _ | ⟨_, hx⟩
    exists a.snd; left; left
    obtain ⟨v, hv⟩ := ih hx
    exists v
    rcases hv with hv | hv
    left; right; assumption
    right; right; assumption

public instance : Mul PrimeFactors where
  mul a b := {
    factors := merge_factors a.factors b.factors
    factors_prime := by
      obtain ⟨as, prime_as, ha⟩ := a
      obtain ⟨bs, prime_bs, hb⟩ := b
      dsimp; clear ha hb
      intro p hp
      have ⟨v, h⟩ := of_mem_merge_factors hp
      change IsPrime (p.fst, v).fst
      rcases h with h | h
      apply prime_as; assumption
      apply prime_bs; assumption
    factors_sorted := by
      obtain ⟨as, ha, sorted_as⟩ := a
      obtain ⟨bs, hb, sorted_bs⟩ := b
      dsimp; clear ha hb
      induction as, bs using merge_factors_rec with
      | nil_left => rwa [merge_factors_nil_left]
      | nil_right => rwa [merge_factors_nil_right]
      | cons_lt a b as bs h ih =>
        rw [merge_factors_cons_lt h]
        apply List.Pairwise.cons
        · intro x hx
          have ⟨v, h⟩ := of_mem_merge_factors hx
          rcases h with h' | h'
          show a.fst < (x.fst, v).fst
          apply (List.pairwise_cons.mp sorted_as).left
          assumption
          show a.fst < (x.fst, v).fst
          apply Nat.lt_of_lt_of_le h
          cases h'; apply Nat.le_refl
          apply Nat.le_of_lt
          apply (List.pairwise_cons.mp sorted_bs).left
          assumption
        · apply ih
          exact sorted_as.tail
          assumption
      | cons_gt a b as bs h ih =>
        rw [merge_factors_cons_gt h]
        apply List.Pairwise.cons
        · intro x hx
          have ⟨v, h⟩ := of_mem_merge_factors hx
          rcases h with h' | h'
          show b.fst < (x.fst, v).fst
          apply Nat.lt_of_lt_of_le h
          cases h'; apply Nat.le_refl
          apply Nat.le_of_lt
          apply (List.pairwise_cons.mp sorted_as).left
          assumption
          show b.fst < (x.fst, v).fst
          apply (List.pairwise_cons.mp sorted_bs).left
          assumption
        · apply ih
          assumption
          exact sorted_bs.tail
      | cons_eq a b as bs h ih =>
        rw [merge_factors_cons_eq h]
        apply List.Pairwise.cons
        · intro x hx
          dsimp
          have ⟨v, h⟩ := of_mem_merge_factors hx
          rcases h with h' | h'
          show a.fst < (x.fst, v).fst
          apply (List.pairwise_cons.mp sorted_as).left
          assumption
          show a.fst < (x.fst, v).fst
          rw [h]
          apply (List.pairwise_cons.mp sorted_bs).left
          assumption
        · apply ih
          exact sorted_as.tail
          exact sorted_bs.tail
  }

theorem List.mem_map {as: List α} {f: α -> β} : ∀{x}, x ∈ as.map f ↔ ∃a ∈ as, f a = x := by
  intro x
  induction as with
  | nil => apply Iff.intro <;> nofun
  | cons a as ih =>
    apply Iff.intro
    intro h; rcases h with _ | ⟨_, h⟩
    exists a; apply And.intro _ rfl; left
    have ⟨a, ha, eq⟩ := ih.mp h
    exists a; apply And.intro _ eq; right; assumption
    rintro ⟨a, ha, rfl⟩
    cases ha; left; right; apply ih.mpr
    exists a

public instance : Pow PrimeFactors ℕ where
  pow a n := {
    factors := a.factors.map (fun a => (a.fst, a.snd + n))
    factors_prime := by
      obtain ⟨as, prime_as, ha⟩ := a
      dsimp; clear ha
      intro p hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      show IsPrime (a.fst)
      apply prime_as
      assumption
    factors_sorted := by
      obtain ⟨as, ha, sorted_as⟩ := a
      dsimp; clear ha
      induction as with
      | nil => apply List.Pairwise.nil
      | cons a as ih =>
        apply List.Pairwise.cons _ (ih sorted_as.tail)
        intro a ha
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha
        dsimp; apply (List.pairwise_cons.mp sorted_as).left
        assumption
  }

end PrimeFactors
