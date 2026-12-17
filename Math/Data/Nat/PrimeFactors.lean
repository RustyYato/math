module

public import Math.Data.Nat.Prime
public import Math.Data.FreeMonoid.Basic
public import Math.Data.DFinsupp.Defs

import Math.Algebra.Monoid.Defs.Lemmas

namespace Math

@[ext] public structure PrimeFactors where
  factors: List (ℕ × ℕ)
  factors_prime : ∀p ∈ factors, IsPrime p.1
  factors_sorted : factors.Pairwise (fun a b => a.1 < b.1)
  factors_pow_pos : ∀p ∈ factors, 0 < p.2

namespace PrimeFactors

public instance : One PrimeFactors where
  one := {
    factors := []
    factors_prime := nofun
    factors_sorted := List.Pairwise.nil
    factors_pow_pos := nofun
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
public theorem merge_factors_cons_eq': merge_factors ((x, a)::as) ((x, b)::bs) = (x, a + b)::merge_factors as bs := by
  rw [merge_factors_cons_eq]; rfl
variable (as bs: List (ℕ × ℕ)) in
inductive MemMergeFactors : ℕ × ℕ -> Prop where
| left_only (a: ℕ × ℕ) : a ∈ as -> MemMergeFactors a
| right_only (b: ℕ × ℕ) : b ∈ bs -> MemMergeFactors b
| merge (k a b: ℕ) : (k, a) ∈ as -> (k, b) ∈ bs -> MemMergeFactors (k, a + b)

theorem of_mem_merge_factors
  : ∀{x}, x ∈ merge_factors as bs -> MemMergeFactors as bs x := by
  intro x hx
  induction as, bs using merge_factors_rec with
  | nil_left => apply MemMergeFactors.right_only; assumption
  | nil_right => apply MemMergeFactors.left_only; assumption
  | cons_lt a b as bs h ih =>
    rw [merge_factors_cons_lt h] at hx
    rcases hx with _ | ⟨_, hx⟩
    apply MemMergeFactors.left_only; left
    cases ih hx with
    | left_only => apply MemMergeFactors.left_only; right; assumption
    | right_only => apply MemMergeFactors.right_only; assumption
    | merge =>
      apply MemMergeFactors.merge
      right; assumption; assumption
  | cons_gt a b as bs h ih =>
    rw [merge_factors_cons_gt h] at hx
    rcases hx with _ | ⟨_, hx⟩
    apply MemMergeFactors.right_only; left
    cases ih hx with
    | left_only => apply MemMergeFactors.left_only; assumption
    | right_only => apply MemMergeFactors.right_only; right; assumption
    | merge =>
      apply MemMergeFactors.merge
      assumption; right; assumption
  | cons_eq a b as bs h ih =>
    rw [merge_factors_cons_eq h] at hx
    rcases hx with _ | ⟨_, hx⟩
    apply MemMergeFactors.merge; left; rw [h]; left
    cases ih hx with
    | left_only => apply MemMergeFactors.left_only; right; assumption
    | right_only => apply MemMergeFactors.right_only; right; assumption
    | merge =>
      apply MemMergeFactors.merge
      right; assumption; right; assumption

public instance : Mul PrimeFactors where
  mul a b := {
    factors := merge_factors a.factors b.factors
    factors_prime := by
      obtain ⟨as, prime_as, ha⟩ := a
      obtain ⟨bs, prime_bs, hb⟩ := b
      dsimp; clear ha hb
      intro p hp
      cases of_mem_merge_factors hp with
      | left_only => apply prime_as; assumption
      | right_only => apply prime_bs; assumption
      | merge k a b => dsimp; apply prime_as (k, _); assumption
    factors_sorted := by
      obtain ⟨as, ha, sorted_as, ha'⟩ := a
      obtain ⟨bs, hb, sorted_bs, hb'⟩ := b
      dsimp; clear ha hb ha' hb'
      induction as, bs using merge_factors_rec with
      | nil_left => rwa [merge_factors_nil_left]
      | nil_right => rwa [merge_factors_nil_right]
      | cons_lt a b as bs h ih =>
        rw [merge_factors_cons_lt h]
        apply List.Pairwise.cons
        · intro x hx
          cases of_mem_merge_factors hx with
          | left_only =>
            apply (List.pairwise_cons.mp sorted_as).left
            assumption
          | right_only _ h' =>
            apply Nat.lt_of_lt_of_le h
            cases h'; apply Nat.le_refl
            apply Nat.le_of_lt
            apply (List.pairwise_cons.mp sorted_bs).left
            assumption
          | merge k a b =>
            show _ < (k, a).fst
            apply (List.pairwise_cons.mp sorted_as).left
            assumption
        · apply ih
          exact sorted_as.tail
          assumption
      | cons_gt a b as bs h ih =>
        rw [merge_factors_cons_gt h]
        apply List.Pairwise.cons
        · intro x hx
          cases of_mem_merge_factors hx with
          | right_only =>
            apply (List.pairwise_cons.mp sorted_bs).left
            assumption
          | left_only _ h' =>
            apply Nat.lt_of_lt_of_le h
            cases h'; apply Nat.le_refl
            apply Nat.le_of_lt
            apply (List.pairwise_cons.mp sorted_as).left
            assumption
          | merge k a b =>
            show _ < (k, b).fst
            apply (List.pairwise_cons.mp sorted_bs).left
            assumption
        · apply ih
          assumption
          exact sorted_bs.tail
      | cons_eq a b as bs h ih =>
        rw [merge_factors_cons_eq h]
        apply List.Pairwise.cons
        · intro x hx
          cases of_mem_merge_factors hx with
          | left_only _ h' =>
            apply (List.pairwise_cons.mp sorted_as).left
            assumption
          | right_only _ h' =>
            rw [h]
            apply (List.pairwise_cons.mp sorted_bs).left
            assumption
          | merge k a b =>
            dsimp
            show _ < (k, a).fst
            apply (List.pairwise_cons.mp sorted_as).left
            assumption
        · apply ih
          exact sorted_as.tail
          exact sorted_bs.tail
    factors_pow_pos p hp := by
      cases of_mem_merge_factors hp with
      | left_only _  h=> exact a.factors_pow_pos _ h
      | right_only _ h => exact b.factors_pow_pos _ h
      | merge k a' b' =>
        apply Nat.add_pos_left
        apply a.factors_pow_pos (k, a')
        assumption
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
  pow a n :=
  match n with
  | 0 => 1
  | n + 1 =>
  {
    factors := a.factors.map (fun a => (a.fst, a.snd * (n + 1)))
    factors_prime := by
      obtain ⟨as, prime_as, ha⟩ := a
      dsimp; clear ha
      intro p hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      show IsPrime (a.fst)
      apply prime_as
      assumption
    factors_sorted := by
      obtain ⟨as, ha, sorted_as, ha'⟩ := a
      dsimp; clear ha ha'
      induction as with
      | nil => apply List.Pairwise.nil
      | cons a as ih =>
        apply List.Pairwise.cons _ (ih sorted_as.tail)
        intro a ha
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha
        dsimp; apply (List.pairwise_cons.mp sorted_as).left
        assumption
    factors_pow_pos a ha := by
      obtain ⟨a', ha, rfl⟩ := List.mem_map.mp ha
      dsimp; apply Nat.mul_pos
      apply a.factors_pow_pos
      assumption
      apply Nat.zero_lt_succ
  }

public instance : IsComm PrimeFactors where
  mul_comm as bs := by
    obtain ⟨as, ha₀, ha₁, ha₂⟩ := as
    obtain ⟨bs, hb₀, hb₁, hb₂⟩ := bs
    ext1; change merge_factors _ _ = merge_factors _ _
    dsimp; clear ha₀ ha₁ ha₂ hb₀ hb₁ hb₂
    induction as, bs using merge_factors_rec with
    | nil_left => rw [merge_factors_nil_left, merge_factors_nil_right]
    | nil_right => rw [merge_factors_nil_left, merge_factors_nil_right]
    | cons_lt _ _ _ _ h =>
      rw [merge_factors_cons_lt h, merge_factors_cons_gt h]
      congr
    | cons_gt _ _ _ _ h =>
      rw [merge_factors_cons_lt h, merge_factors_cons_gt h]
      congr
    | cons_eq _ _ _ _ h  =>
      rw [merge_factors_cons_eq h, merge_factors_cons_eq h.symm, add_comm]
      congr

instance : IsLawfulOne PrimeFactors where
  mul_one _ := by rw [mul_comm]; rfl
  one_mul a := rfl

public instance : IsMonoid PrimeFactors where
  mul_assoc a b c := by
    ext1; show merge_factors (merge_factors a.factors b.factors) c.factors =  merge_factors a.factors (merge_factors b.factors c.factors)
    generalize a.factors = as
    generalize b.factors = bs
    generalize c.factors = cs; clear a b c
    induction as generalizing bs cs with
    | nil => rfl
    | cons a as iha =>
    induction bs generalizing cs with
    | nil => rfl
    | cons b bs ihb =>
    induction cs with
    | nil => rw [merge_factors_nil_right, merge_factors_nil_right]
    | cons c cs ihc =>
      obtain ⟨a, va⟩ := a; obtain ⟨b, vb⟩ := b; obtain ⟨c, vc⟩ := c
      rcases Nat.lt_trichotomy a b with a_lt_b | a_eq_b | b_lt_a
      <;> rcases Nat.lt_trichotomy a c with a_lt_c | a_eq_c | c_lt_a
      any_goals rcases Nat.lt_trichotomy b c with b_lt_c | rfl | c_lt_b
      any_goals subst a_eq_b
      any_goals subst a_eq_c
      iterate 6 any_goals first
        |rw [merge_factors_cons_lt a_lt_b]|rw [merge_factors_cons_lt a_lt_c]
        |rw [merge_factors_cons_lt b_lt_c]|rw [merge_factors_cons_gt c_lt_a]
        |rw [merge_factors_cons_gt b_lt_a]|rw [merge_factors_cons_gt c_lt_b]
        |rw [iha]|rw [ihb]|rw [ihc]|rw [merge_factors_cons_eq']
      · nomatch Nat.lt_asymm b_lt_c a_lt_b
      · nomatch Nat.lt_asymm (Nat.lt_trans a_lt_b b_lt_c) c_lt_a
      · rw [←ihc, merge_factors_cons_lt a_lt_b]
      · rw [Nat.add_assoc]
      · nomatch Nat.lt_irrefl _ c_lt_b
      · nomatch Nat.lt_irrefl _ c_lt_a
      · rw [←ihc, merge_factors_cons_eq']
      · nomatch Nat.lt_asymm (Nat.lt_trans c_lt_b b_lt_a) a_lt_c
      · nomatch Nat.lt_irrefl _ b_lt_a
      · nomatch Nat.lt_asymm b_lt_a c_lt_b
      · rw [←ihc, merge_factors_cons_gt b_lt_a]
  pown_zero a := rfl
  pown_succ a n := by
    cases n with
    | zero =>
      change a ^ 1 = 1 * a; rw [one_mul]
      ext1; change List.map _ _ = _
      obtain ⟨a, h₀, h₁, h₂⟩ := a; dsimp
      clear h₀ h₁ h₂
      induction a with
      | nil => rfl
      | cons a as ih =>
        show _::_ = _; congr
        dsimp; rw [mul_one]
    | succ n =>
    obtain ⟨a, h₀, h₁, h₂⟩ := a
    ext1; change List.map _ _ = merge_factors (List.map _ _) _
    dsimp; clear h₀ h₁ h₂
    induction a with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons, List.map_cons, merge_factors_cons_eq']
      congr 1

theorem merge_factors_lemma₀ (ha: ∀x ∈ as, 0 < x.snd) : merge_factors ks [] = merge_factors ks as -> as = [] := by
  intro eq; rw [merge_factors_nil_right] at eq
  induction ks, as using merge_factors_rec with
  | nil_left => symm; assumption
  | nil_right => rfl
  | cons_lt k a ks as h ih =>
    rw [merge_factors_cons_lt h] at eq
    apply ih; assumption; exact  (List.cons.inj eq).right
  | cons_gt k a ks as h ih =>
    rw [merge_factors_cons_gt h] at eq
    cases (List.cons.inj eq).left
    nomatch Nat.lt_irrefl _ h
  | cons_eq k a ks as h ih =>
    rw [merge_factors_cons_eq h] at eq
    have := Nat.add_lt_add_left (ha a (.head _)) k.snd
    rw [Nat.add_zero] at this
    rw (occs := [1]) [(Prod.mk.inj (List.cons.inj eq).left).right] at this
    nomatch Nat.lt_irrefl _ this

public instance : IsLeftCancel PrimeFactors where
  of_mul_left {k a b} h := by
    obtain ⟨k, h₀, h₁, pos_k⟩ := k
    obtain ⟨a, h₃, h₄, pos_a⟩ := a
    obtain ⟨b, h₆, h₇, pos_b⟩ := b
    congr; replace h : merge_factors _ _ = merge_factors _ _ := congrArg factors h
    dsimp at h; clear h₀ h₁ h₃ h₄ h₆ h₇
    induction hlen:k.length + a.length + b.length using Nat.strongRecOn
      generalizing k a b with
    | _ len ih =>
    subst hlen
    cases k with
    | nil => assumption
    | cons k ks =>
      cases a with
      | nil =>
        cases b with
        | nil => rfl
        | cons b bs => nomatch merge_factors_lemma₀ pos_b h
      | cons a as =>
        cases b with
        | nil => nomatch merge_factors_lemma₀ pos_a h.symm
        | cons b bs =>
          obtain ⟨a, va⟩ := a
          obtain ⟨b, vb⟩ := b
          obtain ⟨k, vk⟩ := k
          rcases Nat.lt_trichotomy k a with k_lt_a | k_eq_a | a_lt_k <;>
          rcases Nat.lt_trichotomy k b with k_lt_b | k_eq_b | b_lt_k
          iterate 2 any_goals first
            |rw [merge_factors_cons_lt k_lt_b] at h|rw [merge_factors_cons_lt k_lt_a] at h
            |rw [merge_factors_cons_gt a_lt_k] at h|rw [merge_factors_cons_gt b_lt_k] at h
            |rw [merge_factors_cons_eq k_eq_a] at h|rw [merge_factors_cons_eq k_eq_b] at h
          · apply ih _ _ _ _ _ _ _ _ (List.cons.inj h).right rfl
            · dsimp; rw [Nat.add_assoc ks.length, Nat.add_assoc (ks.length + 1)]
              apply Nat.add_lt_add_right
              apply Nat.lt_succ_self
            · intro p hp; apply pos_k; right; assumption
            · assumption
            · assumption
          · clear ih
            subst k
            dsimp at h
            have := Nat.add_lt_add_left (pos_b (b, vb) (.head _)) vk
            rw [Nat.add_zero] at this
            rw (occs := [1]) [(Prod.mk.inj (List.cons.inj h).left).right] at this
            nomatch Nat.lt_irrefl _ this
          · clear ih
            rw[(Prod.mk.inj (List.cons.inj h).left).left] at b_lt_k
            nomatch Nat.lt_irrefl _ b_lt_k
          · clear ih
            subst k
            dsimp at h
            have := Nat.add_lt_add_left (pos_a (a, va) (.head _)) vk
            rw [Nat.add_zero] at this
            rw (occs := [1]) [(Prod.mk.inj (List.cons.inj h).left).right] at this
            nomatch Nat.lt_irrefl _ this
          · cases of_add_left (Prod.mk.inj (List.cons.inj h).left).right
            subst k; congr; apply ih _ _ _ _ _ _ _ _ (List.cons.inj h).right rfl
            · dsimp; apply Nat.add_lt_add; apply Nat.add_lt_add
              all_goals apply Nat.lt_succ_self
            · intro p hp; apply pos_k; right; assumption
            · intro p hp; apply pos_a; right; assumption
            · intro p hp; apply pos_b; right; assumption
          · clear ih; dsimp at h
            rw[(Prod.mk.inj (List.cons.inj h).left).left] at b_lt_k
            nomatch Nat.lt_irrefl _ b_lt_k
          · clear ih
            rw[(Prod.mk.inj (List.cons.inj h).left).left] at a_lt_k
            nomatch Nat.lt_irrefl _ a_lt_k
          · clear ih
            rw[(Prod.mk.inj (List.cons.inj h).left).left] at a_lt_k
            nomatch Nat.lt_irrefl _ a_lt_k
          · have := List.cons.inj h
            cases this.left; congr; apply ih _ _ _ _ _ _ _ _ this.right rfl
            · dsimp; rw [Nat.add_assoc (_ + 1), Nat.add_assoc (_ + 1)]
              apply Nat.add_lt_add_left
              apply Nat.add_lt_add
              apply Nat.lt_succ_self
              apply Nat.lt_succ_self
            · assumption
            · intro p hp; apply pos_a; right; assumption
            · intro p hp; apply pos_b; right; assumption

@[expose] public def eval (a: PrimeFactors) := a.factors.foldr (fun i acc => i.fst ^ i.snd * acc) 1

def find_power (p: ℕ) (hp: IsPrime p) (n: ℕ) (hn: n ≠ 0) : ℕ :=
  if h:p ∣ n then
    find_power p hp (n / p) (by
      intro hx
      have := Nat.div_mul_cancel h
      rw [hx, zero_mul] at this
      exact hn this.symm) + 1
  else
    0
termination_by n
decreasing_by
  refine Nat.div_lt_self ?_ ?_
  exact Nat.ne_zero_iff_zero_lt.mp hn
  apply Nat.one_lt_prime
  assumption

theorem find_power_pos (p: ℕ) (hp: IsPrime p) (n: ℕ) (hn: n ≠ 0) (h: p ∣ n) : 0 < find_power p hp n hn := by
  unfold find_power
  rw [dite_eq_left h]
  apply Nat.zero_lt_succ

theorem find_power_spec (n p: ℕ) (hp: IsPrime p) (hn: n ≠ 0) :
  p ^ find_power p hp n hn ∣ n := by
  induction n, hn using find_power.induct p hp with
  | case2 =>
    unfold find_power; rw [dite_eq_right, pown_zero]
    apply Nat.one_dvd
    assumption
  | case1 n hn p_dvd_n ih =>
    unfold find_power
    rw [dite_eq_left, pown_succ]
    conv => { rhs; rw [←Nat.div_mul_cancel p_dvd_n] }
    apply Nat.mul_dvd_mul
    assumption
    apply Nat.dvd_refl
    assumption

theorem of_gt_find_power (n p: ℕ) (hp: IsPrime p) (hn: n ≠ 0) :
  ∀i, find_power p hp n hn < i -> ¬p ^ i ∣ n := by
  intro i hi pi_dvd_n
  apply Nat.not_le.mpr hi
  clear hi
  induction n, hn using find_power.induct p hp generalizing i with
  | case2 n hn p_not_dvd_n =>
    unfold find_power; rw [dite_eq_right p_not_dvd_n]
    cases i with
    | zero => rfl
    | succ i => nomatch p_not_dvd_n (Nat.dvd_of_pow_dvd (Nat.le_add_left _ _) pi_dvd_n)
  | case1 n hn p_dvd_n ih =>
    cases i with
    | zero => apply Nat.zero_le
    | succ i =>
      unfold find_power
      rw [dite_eq_left p_dvd_n]; apply Nat.succ_le_succ
      apply ih;
      apply Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero (n := p) (fun h => zero_not_prime (h ▸ hp)))
      rwa [Nat.div_mul_cancel p_dvd_n]

@[semireducible] def factors_of (n: ℕ) (hn: n ≠ 0) : List (ℕ × ℕ) :=
  if n_ne_one:n = 1 then
    []
  else
    let p := n.minFactor
    let i := find_power p (Nat.minFactor_prime _ n_ne_one) n hn
    (p, i)::factors_of (n / p ^ i) (by
      intro h
      have := congrArg (fun x => x * p ^ i) h
      rw [zero_mul, Nat.div_mul_cancel] at this
      contradiction
      exact find_power_spec n p (Nat.minFactor_prime n n_ne_one) hn)
decreasing_by
  refine Nat.div_lt_self ?_ ?_
  · exact Nat.ne_zero_iff_zero_lt.mp hn
  · refine Nat.one_lt_pow ?_ ?_
    · intro h
      unfold find_power at h
      split at h
      contradiction
      clear h; rename_i h
      apply h
      exact Nat.minFactor_dvd n
    · refine Nat.one_lt_prime n.minFactor ?_
      exact Nat.minFactor_prime n n_ne_one

structure MemFactorsOf (n p i: ℕ): Prop where
  prime: IsPrime p
  factor: p ^ i ∣ n
  max_factor: ∀j, i < j -> ¬p ^ j ∣ n
  pow_pos: 0 < i

theorem mem_factors_of {n hn p} : p ∈ factors_of n hn -> MemFactorsOf n p.fst p.snd := by
  intro hp
  induction n, hn using factors_of.induct with
  | case1 =>
    unfold factors_of at hp
    rw [dite_eq_left rfl] at hp
    contradiction
  | case2 n n_pos n_ne_one p' i' ih =>
    dsimp [p', i'] at ih; clear p' i'
    unfold factors_of at hp
    rw [dite_eq_right n_ne_one] at hp
    dsimp at hp
    rcases hp with _ | ⟨_, hp⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · apply Nat.minFactor_prime
        assumption
      · apply find_power_spec
      · apply of_gt_find_power
      · dsimp; apply find_power_pos
        exact Nat.minFactor_dvd n
    · replace ih := ih hp
      refine ⟨ih.prime, ?_, ?_, ih.pow_pos⟩
      · apply Nat.dvd_trans ih.factor
        apply Nat.div_dvd_of_dvd
        apply find_power_spec
      · intro j lt_j pow_j_dvd
        apply ih.max_factor j lt_j
        apply Nat.dvd_iff_gcd_eq_left.mp
        rw [Nat.gcd_mul_coprime, Nat.div_mul_cancel]
        apply Nat.dvd_iff_gcd_eq_left.mpr
        assumption
        apply find_power_spec
        apply (Nat.gcd_eq_one_if_no_common_prime_factor _ _).mp
        intro p' hp' ha hb
        replace ha := Nat.prime_of_dvd_pow hp' ha
        replace hb := Nat.prime_of_dvd_pow hp' hb
        rcases Nat.prime_gcd_eq_one_or_dvd n.minFactor p.fst (Nat.minFactor_prime _ n_ne_one) with h | h
        replace h := Nat.dvd_trans (Nat.dvd_gcd hb ha) (Nat.dvd_one.mpr h)
        cases Nat.dvd_one.mp h
        exact one_not_prime hp'
        rcases Nat.prime_gcd_eq_one_or_dvd p.fst n.minFactor ih.prime with h | h'
        replace h := Nat.dvd_trans (Nat.dvd_gcd ha hb) (Nat.dvd_one.mpr h)
        cases Nat.dvd_one.mp h
        exact one_not_prime hp'
        have := Nat.dvd_antisymm h h'
        obtain ⟨p, i⟩ := p; dsimp at this ih
        subst p
        clear h h' ha hb hp' p'
        apply of_gt_find_power n n.minFactor (Nat.minFactor_prime _ n_ne_one) n_pos
          (find_power n.minFactor (Nat.minFactor_prime _ n_ne_one) n n_pos + 1) (Nat.lt_succ_self _)

        have := Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.succ_le_of_lt ih.pow_pos)) ih.factor
        simp only [Nat.succ_eq_add_one, Nat.zero_add, Nat.pow_one] at this
        rw [Nat.pow_succ]
        conv => {
          rhs; rw [←Nat.div_mul_cancel (find_power_spec n n.minFactor (Nat.minFactor_prime _ n_ne_one) n_pos), Nat.mul_comm]
        }
        apply Nat.mul_dvd_mul_left
        assumption

public def of (n: ℕ) (hn: n ≠ 0) : PrimeFactors where
  factors := factors_of n hn
  factors_prime p hp := (mem_factors_of hp).prime
  factors_pow_pos p hp := (mem_factors_of hp).pow_pos
  factors_sorted := by
    induction n, hn using factors_of.induct with
    | case1 =>
      unfold factors_of;
      apply List.Pairwise.nil
    | case2 n n_ne_zero n_ne_one p i ih =>
      unfold factors_of; rw [dite_eq_right n_ne_one]
      change (List.Pairwise _ ((p, i)::(factors_of (n / p ^ i) _)))
      apply List.Pairwise.cons
      · intro (p', j) h
        dsimp
        replace h := mem_factors_of h; dsimp at h
        have := h.factor
        apply Nat.not_le.mp
        intro h; replace h := Nat.lt_or_eq_of_le h
        rcases h with p'_lt_p | rfl
        · refine Nat.not_le_of_lt p'_lt_p (Nat.minFactor_min n p' ?_ (Nat.one_lt_prime _ h.prime))
          apply Nat.dvd_trans (Nat.dvd_trans _ h.factor)
          apply Nat.div_dvd_of_dvd
          apply find_power_spec
          refine Nat.div_pow_of_pos p' j ?_
          exact h.pow_pos
        · refine of_gt_find_power n p (Nat.minFactor_prime _ n_ne_one) n_ne_zero (i + j) ?_ ?_
          · refine Nat.lt_add_of_pos_right ?_
            exact h.pow_pos
          · rw [Nat.pow_add]
            apply Nat.mul_dvd_of_dvd_div
            apply find_power_spec
            exact h.factor
      · assumption

@[expose] public def ι (p: ℕ) (hp: IsPrime p) : PrimeFactors where
  factors := [(p, 1)]
  factors_prime := by intro x h; cases h; assumption; contradiction
  factors_pow_pos := by intro x h; cases h; apply Nat.zero_lt_succ; contradiction
  factors_sorted := List.pairwise_singleton _ _

public theorem extract_of_step (n: ℕ)
  (p: ℕ) (hp: IsPrime p) (i: ℕ) (h: p ^ i ∣ n) (hn: n ≠ 0) :
  of n hn =
  ι p hp ^ i * of (n / (p ^ i)) (by
      intro h
      have := congrArg (fun x => x * p ^ i) h
      rw [zero_mul, Nat.div_mul_cancel] at this
      contradiction
      assumption) := by
  cases i with
  | zero => simp; rw [pown_zero, one_mul]
  | succ i =>
    ext1; change factors_of _ _ = merge_factors [(p, 1 * (i + 1))] (factors_of _ _)
    rw [one_mul]
    induction n, hn using factors_of.induct with
    | case1 =>
      rcases Nat.pow_eq_one.mp (Nat.dvd_one.mp h) with h | h
      subst p; nomatch one_not_prime hp
      contradiction
    | case2 n n_ne_zero n_ne_one p' i' ih =>
      have := Nat.minFactor_min n p (by
        apply Nat.dvd_trans _ h
        refine Nat.div_pow_of_pos p (i + 1) ?_
        apply Nat.zero_lt_succ) (Nat.one_lt_prime p hp)
      rcases Nat.lt_trichotomy p p' with h₀ | h₀ | h₀
      · sorry
      · subst p
        rcases Nat.lt_trichotomy (i + 1) i' with h₁ | h₁ | h₁
        · unfold factors_of
          rw [dite_eq_right n_ne_one]
          sorry
        · rw (occs := [1]) [h₁]
          conv => {
            lhs; unfold factors_of
            rw [dite_eq_right n_ne_one]
          }
          dsimp
          sorry
        · nomatch of_gt_find_power n _ hp n_ne_zero _ h₁ h
      · sorry

theorem of_step (n: ℕ) (hn: 1 < n) :
  let p := n.minFactor
  let hp := Nat.minFactor_prime _ (Nat.ne_of_gt hn)
  let i := find_power n.minFactor hp n (Nat.ne_zero_of_lt hn)
  of n (Nat.ne_zero_of_lt hn) =
  ι p hp ^ i * of (n / (p ^ i)) (by
      intro h
      have := congrArg (fun x => x * p ^ i) h
      rw [zero_mul, Nat.div_mul_cancel] at this
      rw [this] at hn
      contradiction
      exact find_power_spec n p hp (Nat.ne_zero_of_lt hn)) := by
  ext1; change factors_of _ _ = merge_factors _ (factors_of _ _)
  conv => { lhs; unfold factors_of }
  dsimp; rw [dite_eq_right (Nat.ne_of_gt hn)]
  let p := n.minFactor
  let hp := Nat.minFactor_prime _ (Nat.ne_of_gt hn)
  let i := find_power n.minFactor hp n (Nat.ne_zero_of_lt hn)
  change (p, i)::_ = merge_factors ((ι p hp) ^ i).factors (factors_of (n / (p ^ i)) _)
  sorry

@[expose] public def equivNonZeroNat : PrimeFactors ≃ { n: ℕ // n ≠ 0 } where
  toFun a := {
    val := eval a
    property := by
      intro h; unfold eval at h
      have : ∀i ∈ a.factors, i.fst ≠ 0 := by
        intro i hi h
        exact zero_not_prime (h ▸ a.factors_prime _ hi)
      revert this h; generalize a.factors = as; clear a
      intro h non_zero
      induction as with
      | nil => contradiction
      | cons a as ih =>
        dsimp at h
        rcases of_mul_eq_zero h with h | h
        nomatch non_zero _ (.head _) (of_pown_eq_zero h).left
        apply ih; assumption
        intro i hi; apply non_zero
        right; assumption
  }
  invFun n := of n n.property
  leftInv a := by
    obtain ⟨a, ha⟩ := a; dsimp; congr
    induction a, ha using factors_of.induct with
    | case1 hn => rfl
    | case2 n n_pos n_ne_one p i ih  =>
      sorry
  rightInv a := by
    dsimp
    sorry

@[expose] public def evalHom : PrimeFactors ↪* ℕ where
  toFun a := equivNonZeroNat.toFun a
  injective := by
    intro a b h; dsimp only at h
    replace h : equivNonZeroNat.toFun a = equivNonZeroNat.toFun b := by ext; exact h
    exact equivNonZeroNat.rightInv.injective h
  map_one := rfl
  map_mul a b := by
    dsimp
    show eval { factors := merge_factors _ _, .. } = eval _ * eval _
    unfold eval; dsimp
    generalize a.factors = as
    generalize b.factors = bs
    clear a b
    induction as, bs using merge_factors_rec with
    | nil_left | nil_right => simp
    | cons_lt a b as bs h ih =>
      rw [merge_factors_cons_lt h]
      dsimp; rw [Nat.mul_assoc]; congr
    | cons_gt a b as bs h ih =>
      rw [merge_factors_cons_gt h]
      dsimp; rw [Nat.mul_left_comm]; congr
    | cons_eq a b as bs h ih =>
      obtain ⟨a, va⟩ := a
      obtain ⟨b, vb⟩ := b
      cases h; rw [merge_factors_cons_eq']
      dsimp; rw [Nat.mul_assoc, Nat.mul_left_comm _ (a ^ vb),
        ←Nat.mul_assoc, Nat.pow_add]
      congr

#print axioms equivNonZeroNat

end PrimeFactors
