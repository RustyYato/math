module

public import Math.Data.Ordinal.Basic
public import Math.Data.Finset.Basic

import Math.Data.Set.Defs
import Math.Order.Set

namespace Math.Ordinal

variable {α β: Type*} {r: α -> α -> Prop} {s: β -> β -> Prop}

public structure FiniteSupportFunction (r: α -> α -> Prop) (s: β -> β -> Prop) where
  toFun: α -> β
  support: Finset α
  spec: ∀x, (∃b, s b (toFun x)) ↔ x ∈ support

namespace FiniteSupportFunction

public instance : Funlike (FiniteSupportFunction r s) α β where
  coeInj a b h := by
    obtain ⟨a, sa, ha⟩ := a
    obtain ⟨b, sb, hb⟩ := b
    congr; ext x
    rw [←ha, ←hb]
    cases h; rfl

@[ext] public theorem ext (f g: FiniteSupportFunction r s) (h: ∀i, f i = g i) : f = g := DFunlike.ext _ _ h

variable [LEM]

theorem exists_larger_finset (as bs: Finset α) : ∃t: Finset α, as ⊆ t ∧ bs ⊆ t := by
  induction as with
  | nil =>
    exists bs; apply And.intro
    nofun; intro; exact id
  | cons a as a_notin_as ih =>
    obtain ⟨t, has, hb⟩ := ih
    rcases em (a ∈ t) with h | h
    · exists t
      apply And.intro
      intro x hx; rw [Finset.mem_insert_unique] at hx
      rcases hx with rfl | hx
      assumption; apply has; assumption
      assumption
    · exists t.insert_unique a h
      apply And.intro
      intro x hx; simp at *;
      rcases hx with hx | hx; left; assumption
      right; apply has; assumption
      intro x hx; simp; right; apply hb; assumption

variable (r s) in public structure Rel (a b: FiniteSupportFunction r s) where
  exists_max_gt : ∃x, s (a x) (b x) ∧ ∀y, r x y -> a y = b y

variable [IsWellOrder r] [IsWellOrder s]

public instance : IsConnected (Rel r s) (· = ·) where
  connected a b := by
    rcases em (∀i, a i = b i) with h | h
    · right; left; ext i
      apply h
    · rw [LEM.not_forall] at h
      have ⟨t, a_le_t, b_le_t⟩ := exists_larger_finset a.support b.support
      replace h : ∃x, a x ≠ b x ∧ ∀y ∈ t, r x y -> a y = b y := by
        clear a_le_t b_le_t
        induction t with
        | nil =>
          obtain ⟨x, hx⟩ := h
          exists x; apply And.intro hx
          nofun
        | cons x t x_not_in_t ih =>
          obtain ⟨m, am_ne_bm, of_gt_m⟩ := ih
          rcases (connected r m x).symm with h | h
          · exists m
            apply And.intro am_ne_bm
            intro y hy m_lt_y; simp at hy
            rcases hy with rfl | hy
            · rcases h with rfl | h
              nomatch irrefl m_lt_y
              nomatch asymm m_lt_y h
            · apply of_gt_m
              assumption; assumption
          rcases em (a x = b x) with ax_eq_bx | ax_ne_bx
          · exists m
            apply And.intro am_ne_bm
            intro y hy m_lt_y; simp at hy
            rcases hy with rfl | hy
            · assumption
            · apply of_gt_m
              assumption; assumption
          · exists x; apply And.intro ax_ne_bx
            intro y hy x_lt_y; simp at hy
            rcases hy with rfl | hy
            nomatch irrefl x_lt_y
            apply of_gt_m
            assumption
            apply htrans <;> assumption
      obtain ⟨m, am_ne_bm, of_gt_m⟩ := h
      rcases connected s (a m) (b m) with h | h | h
      · left; refine ⟨m, h, ?_⟩
        intro y hy
        rcases connected s (a y) (b y) with h' | h' | h'
        · apply of_gt_m
          apply b_le_t
          apply (b.spec _).mp
          exact ⟨_, h'⟩
          assumption
        · assumption
        · apply of_gt_m
          apply a_le_t
          apply (a.spec _).mp
          exact ⟨_, h'⟩
          assumption
      · contradiction
      · right; right; refine ⟨m, h, ?_⟩
        intro y hy; symm
        rcases connected s (a y) (b y) with h' | h' | h'
        · apply of_gt_m
          apply b_le_t
          apply (b.spec _).mp
          exact ⟨_, h'⟩
          assumption
        · assumption
        · apply of_gt_m
          apply a_le_t
          apply (a.spec _).mp
          exact ⟨_, h'⟩
          assumption

public instance : IsTrans (Rel r s) where
  htrans {a b c} h g := by
    obtain ⟨x, ax_lt_bx, of_gt_x⟩ := h
    obtain ⟨y, by_lt_cy, of_gt_y⟩ := g
    replace of_gt_y (z: α) : r y z -> b z = c z := of_gt_y _
    rcases connected r x y with h | h | h
    · have ay_eq_by := of_gt_x _ h
      rw [←ay_eq_by] at by_lt_cy
      refine ⟨y, by_lt_cy, ?_⟩
      intro z hz
      rw [of_gt_x, of_gt_y]
      assumption
      exact trans h hz
    · subst y; refine ⟨x, trans ax_lt_bx by_lt_cy, ?_⟩
      intro z x_lt_z
      rw [of_gt_x, of_gt_y]
      assumption
      assumption
    · rw [of_gt_y _ h] at ax_lt_bx
      refine ⟨x, ax_lt_bx, ?_⟩
      intro z x_lt_z
      rw [of_gt_x, of_gt_y]
      apply htrans <;> assumption
      assumption

omit [IsWellOrder s] in
theorem exists_max_non_zero (a: FiniteSupportFunction r s) (ne_bot: ∃ i b, s b (a i)) : ∃max, (∃b, s b (a max)) ∧ ∀j, r max j -> ∀b, ¬s b (a j) := by
  have ⟨t, ht⟩ : ∃t, a.support ⊆ t := ⟨_, fun _ => id⟩
  obtain ne_bot : ∃i b, s b (a i) := ne_bot
  obtain exists_max : ∃i, (∃b, s b (a i)) ∧
    ∀j ∈ t, r i j -> ∀b, ¬s b (a j) := by
      clear ht
      induction t with
      | nil =>
        obtain ⟨i, b, h⟩ := ne_bot
        refine ⟨i, ⟨b, h⟩, nofun⟩
      | cons x t ha ih =>
        obtain ⟨i, ⟨b, b_lt_ai⟩, h⟩ := ih
        rcases connected r i x with i_lt_x | x_le_i
        · rcases em (∃b, s b (a x)) with ⟨c, c_lt_ax⟩ | hx
          · refine ⟨x, ⟨c, c_lt_ax⟩, ?_⟩
            intro j hj x_lt_j b b_lt_aj; simp at hj
            rcases hj with rfl | hj
            nomatch irrefl x_lt_j
            have := h _ hj (trans i_lt_x x_lt_j) b
            contradiction
          · refine ⟨i, ⟨b, b_lt_ai⟩, ?_⟩
            intro j hj i_lt_j b b_lt_aj
            simp at hj; rcases hj with rfl | hj
            apply hx; exists b
            exact h j hj i_lt_j b b_lt_aj
        · refine ⟨i, ⟨b, b_lt_ai⟩, ?_⟩
          intro j hj i_lt_j b b_lt_aj
          simp at hj; rcases hj with rfl | hj
          rcases x_le_i with rfl | x_lt_i
          nomatch irrefl i_lt_j
          nomatch asymm i_lt_j x_lt_i
          exact h j hj i_lt_j b b_lt_aj
  obtain ⟨max, is_max, of_gt_max⟩ := exists_max; clear ne_bot
  exists max; apply And.intro is_max
  intro j hj b hb
  refine of_gt_max j ?_ hj b hb
  apply ht
  apply (a.spec _).mp
  exists b

open Classical.UniqueChoice

theorem acc_of_le (m : α)
  (below : ∀ g : FiniteSupportFunction r s, (∀ y ∈ g.support, r y m) → Acc (Rel r s) g)
  (f : FiniteSupportFunction r s) (hf : ∀ y ∈ f.support, ¬ r m y) :
  Acc (Rel r s) f := by
  have ⟨bot, ⟨h', not_lt_bot⟩, h⟩ := exists_unique_min (P := fun _ => True) s ⟨f m, True.intro⟩
  replace not_lt_bot :∀x, ¬s x bot := fun x => not_lt_bot x True.intro; clear h h'
  let erase (g: FiniteSupportFunction r s) : FiniteSupportFunction r s := {
    toFun i := if i = m then bot else g i
    support := g.support \ {m}
    spec x := by
      simp; apply flip Iff.trans
      symm; apply and_congr (g.spec x).symm Iff.rfl
      apply Iff.intro
      intro ⟨b, hb⟩
      split at hb; nomatch not_lt_bot _ hb
      apply And.intro
      exists b; assumption
      intro ⟨⟨b, hb⟩, h⟩
      exists b; rwa [ite_eq_right h]
  }
  have acc_erase (g: FiniteSupportFunction r s) (hg : ∀ y ∈ g.support, ¬ r m y)
    : Acc (Rel r s) (erase g) := by
    apply below
    intro x hx; simp [erase] at hx
    obtain ⟨x_in_supp, _⟩ := hx
    rcases connected r x m with _ | _ | h
    assumption
    contradiction
    nomatch hg x x_in_supp h
  clear below
  suffices key : ∀ v t, Acc (Rel r s) t → ∀ g : FiniteSupportFunction r s,
      (∀ y ∈ g.support, ¬ r m y) → g m = v → erase g = t → Acc (Rel r s) g from
    key _ _ (acc_erase f hf) f hf rfl rfl
  clear f hf; intro v
  induction v using wf_induction s with
  | _ v ihv =>
  intro t ht
  induction ht with
  | _ t ht iht =>
  rename_i t'
  intro g g_supp gm_eq_v erase_g_eq_t
  apply Acc.intro
  intro g' ⟨z, g'z_lt_gz, of_gt_z⟩
  rcases connected r m z with m_lt_z | m_eq_z | z_lt_m
  · nomatch g_supp _ ((g.spec z).mp ⟨_, g'z_lt_gz⟩) m_lt_z
  · subst z
    have : ∀ (y : α), y ∈ g'.support → ¬r m y := by
      intro x hx m_lt_x
      apply g_supp x _ m_lt_x
      apply (g.spec _).mp
      have ⟨v, hv⟩ := (g'.spec _).mpr hx
      exists v; show s v (g x); rwa [←of_gt_z]
    apply ihv (g' m) (gm_eq_v ▸ g'z_lt_gz) (erase g') ?_
    · assumption
    · rfl
    · rfl
    · apply acc_erase
      assumption
  · have : ∀ (y : α), y ∈ g'.support → ¬r m y := by
      intro x hx m_lt_x
      apply g_supp x _ m_lt_x
      apply (g.spec _).mp
      have ⟨v, hv⟩ := (g'.spec _).mpr hx
      exists v; show s v (g x); rwa [←of_gt_z]
      apply htrans <;> assumption
    refine iht (erase g') ?_ g' this ((of_gt_z m z_lt_m).trans gm_eq_v) rfl
    subst t
    exists z; apply And.intro
    · show s (if _ then _ else _) (if _ then _ else _)
      rwa [ite_eq_right ?ne, ite_eq_right ?ne]
      intro rfl; nomatch irrefl z_lt_m
    · intro x hx
      unfold erase
      show (if _ then _ else _) = (if _ then _ else _)
      split; rfl; apply of_gt_z
      assumption

public instance : IsWellOrder (Rel r s) where
  wf := by
    refine ⟨?_⟩; intro a
    rcases em (∀i b, ¬s b (a i)) with eq_bot | ne_bot
    · apply Acc.intro
      intro b ⟨x, h, _⟩
      nomatch eq_bot x _ h
    · simp only [LEM.not_forall, LEM.not_not] at ne_bot
      have ⟨max, is_max, of_gt_max⟩ := exists_max_non_zero a ne_bot; clear ne_bot
      induction max using wf_induction r generalizing a with
      | _ max ih =>
      apply acc_of_le max _ _
      · intro y hy max_lt_y
        have ⟨_, hb⟩ := (a.spec _).mpr hy
        exact of_gt_max y max_lt_y _ hb
      intro g hg
      rcases em (∀i b, ¬s b (g i)) with eq_bot | ne_bot
      · apply Acc.intro
        intro b ⟨x, h, _⟩
        nomatch eq_bot x _ h
      simp only [LEM.not_forall, LEM.not_not] at ne_bot
      have ⟨max', is_max', of_gt_max'⟩ := exists_max_non_zero g ne_bot; clear ne_bot
      apply ih max'
      · rcases connected r max' max with _ | rfl | max_lt_max'
        assumption
        · exfalso
          nomatch irrefl <| hg _ ((g.spec _).mp is_max')
        · exact hg _ ((g.spec _).mp is_max')
      · assumption
      · assumption

variable {α₀ β₀ α₁ β₁: Type*}
  {r₀: α₀ -> α₀ -> Prop} {r₁: α₁ -> α₁ -> Prop}
  {s₀: β₀ -> β₀ -> Prop} {s₁: β₁ -> β₁ -> Prop}
  (h: r₀ ≃r r₁) (g: s₀ ≃r s₁)

def map_fsf : Rel r₀ s₀ →r Rel r₁ s₁ where
  toFun f := {
    toFun := g ∘ f ∘ h.symm
    support := {
      toMultiset := f.support.toMultiset.map h
      nodup := by
        apply Multiset.nodup_map
        exact h.inj; exact f.support.nodup
    }
    spec x := by
      apply Iff.trans _ Multiset.mem_map.symm
      show _ ↔ ∃a ∈ f.support, _
      simp [←f.spec]
      apply Iff.intro
      · intro ⟨b, hb⟩
        exists h.symm x
        apply And.intro
        exists g.symm b
        apply map_rel_rev g; simpa
        simp
      · rintro ⟨a, ⟨b, _⟩, rfl⟩
        refine ⟨g b, ?_⟩
        simp; apply map_rel; assumption
  }
  map_rel_iff {a b} := by
    apply Iff.intro
    · intro ⟨x, ax_lt_bx, of_gt_x⟩
      exists h x
      change s₁ (g (a (h.symm _))) (g (b (h.symm _))) ∧ ∀y, r₁ (h x) y -> g (a _) = g (b _)
      apply And.intro
      apply map_rel; simpa
      intro y hy
      congr 1; rw [of_gt_x]
      apply map_rel_rev h; simpa
    · intro ⟨x, ax_lt_bx, of_gt_x⟩
      exists h.symm x
      apply And.intro
      apply map_rel_rev g; assumption
      intro y hy; apply g.inj
      rw [←h.apply_symm y]
      apply of_gt_x
      apply map_rel_rev h.symm
      simpa

omit [LEM] in
theorem apply_map_fsf : (map_fsf h g f: _ -> _) = g ∘ f ∘ h.symm := rfl

public def pow : Ordinal -> Ordinal -> Ordinal :=
  lift₂ (fun r s => type (Rel r s)) <| by
    intro A B C D r₀ s₀ r₁ s₁ _ _ _ _ h g
    apply sound
    exact {
      toRelHom := map_fsf h g
      invFun := map_fsf h.symm g.symm
      leftInv f := by dsimp; ext c; simp [apply_map_fsf]
      rightInv f := by dsimp; ext c; simp [apply_map_fsf]
    }

public instance : Pow Ordinal Ordinal where
  pow := pow
public instance : Pow Ordinal.{u} ℕ where
  pow a n := pow a n

end FiniteSupportFunction
