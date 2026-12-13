module

public import Math.Data.Ordinal.Basic
public import Math.Data.Finset.Basic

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
theorem exists_max_non_zero (a: FiniteSupportFunction r s) (ne_bot: ∃ i b, s b (a i)) : ∃max, ∀j, r max j -> ∀b, ¬s b (a j) := by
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
  exists max
  intro j hj b hb
  refine of_gt_max j ?_ hj b hb
  apply ht
  apply (a.spec _).mp
  exists b

public instance : IsWellOrder (Rel r s) where
  wf := by
    refine ⟨?_⟩; intro a
    rcases em (∀i b, ¬s b (a i)) with eq_bot | ne_bot
    · apply Acc.intro
      intro b ⟨x, h, _⟩
      nomatch eq_bot x _ h
    · simp only [LEM.not_forall, LEM.not_not] at ne_bot
      have ⟨max, of_gt_max⟩ := exists_max_non_zero a ne_bot; clear ne_bot
      have ⟨bot, hbot⟩ : ∃bot, ∀b, ¬s b bot := by
        clear of_gt_max
        induction a max using wf_induction s with
        | _ a ih =>
        rcases em (∃b, s b a) with ⟨b, hb⟩ | h
        apply ih b hb
        exists a; intro b hb; apply h; exists b
      induction max using wf_induction r generalizing a with
      | _ max ih =>
      induction ha:a max using wf_induction s generalizing a with
      | _ max ih' =>
      subst ha; apply Acc.intro
      intro b ⟨x, bx_lt_ax, of_gt_x⟩
      rcases connected r max x with max_lt_x | max_eq_x | x_lt_max
      · nomatch of_gt_max x max_lt_x _ bx_lt_ax
      · subst x
        apply ih' _ bx_lt_ax _ _ rfl
        intro j max_lt_j c
        rw [of_gt_x]; apply of_gt_max
        assumption; assumption
      · sorry

end FiniteSupportFunction
