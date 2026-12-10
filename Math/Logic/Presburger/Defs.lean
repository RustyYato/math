module

import Math.Tactic.Basic

namespace Math

attribute [-instance] Std.LawfulBEqOrd.lawfulBEq Std.instLawfulBEqOfLawfulOrderBEqOfIsPartialOrder

public inductive Term where
| zero
| one
| add (a b: Term)
| var (i: ℕ)

public inductive Formula where
| false
| implies (a b: Formula)
| forall (i: ℕ) (a: Formula)
| exists (i: ℕ) (a: Formula)
| eq (a b: Term)

variable (i: ℕ) in
public inductive Term.ContainsVar : Term -> Prop where
| add_l (a b: Term) : ContainsVar a -> ContainsVar (.add a b)
| add_r (a b: Term) : ContainsVar b -> ContainsVar (.add a b)
| var : ContainsVar (.var i)

variable (i: ℕ) in
public inductive Formula.ContainsVar : Formula -> Prop where
| implies_l (a b: Formula) : ContainsVar a -> ContainsVar (.implies a b)
| implies_r (a b: Formula) : ContainsVar b -> ContainsVar (.implies a b)
| forall (a: Formula) : ContainsVar a -> ContainsVar (.forall v a)
| exists (a: Formula) : ContainsVar a -> ContainsVar (.exists v a)
| eq_l (a b: Term) : a.ContainsVar i -> ContainsVar (.eq a b)
| eq_r (a b: Term) : b.ContainsVar i -> ContainsVar (.eq a b)

variable (i: ℕ) in
public inductive Formula.DeclaresVar : Formula -> Prop where
| implies_l (a b: Formula) : DeclaresVar a -> DeclaresVar (.implies a b)
| implies_r (a b: Formula) : DeclaresVar b -> DeclaresVar (.implies a b)
| forall_body (a: Formula) : DeclaresVar a -> DeclaresVar (.forall v a)
| exists_body (a: Formula) : DeclaresVar a -> DeclaresVar (.exists v a)
| forall (a: Formula) : DeclaresVar (.forall i a)
| exists (a: Formula) : DeclaresVar (.exists i a)

public inductive Formula.Wff : List ℕ -> Formula -> Prop where
| false : Wff ctx .false
| implies (a b: Formula) : Wff ctx a -> Wff ctx b -> Wff ctx (.implies a b)
| forall (i: ℕ) (a: Formula) : ¬a.DeclaresVar i -> i ∉ ctx -> Wff (i::ctx) a -> Wff ctx (.forall i a)
| exists (i: ℕ) (a: Formula) : ¬a.DeclaresVar i -> i ∉ ctx -> Wff (i::ctx) a -> Wff ctx (.exists i a)
| eq (a b: Term) :
  (∀i, a.ContainsVar i -> i ∈ ctx) ->
  (∀i, b.ContainsVar i -> i ∈ ctx) ->
  Wff ctx (.eq a b)

@[expose] public def Term.subst' (subst: Term) (pos: ℕ) : Term -> Term
| .zero => .zero
| .one => .one
| .add a b => .add (subst' subst pos a) (subst' subst pos b)
| .var i => bif i == pos then subst else .var i

@[expose] public def Term.subst (term subst: Term) (pos: ℕ) : Term :=
  subst' subst pos term

@[expose] public def Formula.subst (subst: Term) (pos: ℕ) : Formula -> Formula
| .false => .false
| .implies a b => .implies (a.subst subst pos) (b.subst subst pos)
| .forall i a => .forall i (a.subst subst pos)
| .exists i a => .exists i (a.subst subst pos)
| .eq a b => .eq (a.subst subst pos) (b.subst subst pos)

public inductive Formula.Provable : List ℕ -> List Formula -> Formula -> Prop where
-- logic
| assumption :
  a ∈ ctx ->
  a.Wff vars ->
  Provable vars ctx a
| implies_intro :
  Provable vars (a::ctx) b ->
  Provable vars ctx (.implies a b)
| implies_elim :
  Provable vars ctx (.implies a b) ->
  Provable vars ctx a ->
  Provable vars ctx b
| forall_intro :
  i ∉ vars ->
  (∀t, Provable (i::vars) ctx (a.subst t i)) ->
  Provable vars ctx (.forall i a)
| forall_elim :
  i ∉ vars ->
  Provable vars ctx (.forall i a) ->
  ∀t f, a.subst t i = f -> Provable vars ctx f
| exists_intro (t: Term) :
  i ∉ vars ->
  Provable vars ctx (a.subst t i) ->
  Provable vars ctx (.exists i a)
| exists_elim  :
  i ∉ vars ->
  Provable vars ctx (.exists i a) ->
  Provable vars ctx (.forall i (.implies a b)) ->
  Provable vars ctx b

-- axioms
| eq_refl : Provable vars ctx (.eq a a)
| eq_symm : Provable vars ctx (.eq a b) -> Provable vars ctx (.eq b a)
| eq_trans : Provable vars ctx (.eq a b) -> Provable vars ctx (.eq b c) -> Provable vars ctx (.eq a c)
| eq_congr :
  Provable vars ctx (.eq a c) ->
  Provable vars ctx (.eq b d) ->
  Provable vars ctx (.eq (.add a b) (.add c d))

| add_one_inj :
  Provable vars ctx (.eq (.add a .one) (.add b .one)) ->
  Provable vars ctx (.eq a b)
| add_zero : Provable vars ctx (.eq (.add a .zero) a)
| add_succ : Provable vars ctx (.eq (.add a (.add b .one)) (.add (.add a b) .one))
| ind (i: ℕ) (motive: Formula) :
  i ∉ vars ->
  motive.Wff (i::vars) ->
  Provable vars ctx (.implies
    (motive.subst .zero i)
    (.implies
      (.forall i (.implies motive (motive.subst ((.add (.var i) .one)) i)))
      (.forall i motive)))

@[expose] public def Term.eval (term: Term) (f: ∀i: ℕ, term.ContainsVar i -> ℕ) : ℕ :=
  match term with
  | .zero => 0
  | .one => 1
  | .var i => f i .var
  | .add a b => a.eval (fun i h => f i (.add_l _ _ h)) + b.eval (fun i h => f i (.add_r _ _ h))

public theorem Formula.Wff.eq_left (h: Wff ctx (.eq a b)) : (∀i, a.ContainsVar i -> i ∈ ctx) := by
  cases h; assumption
public theorem Formula.Wff.eq_right (h: Wff ctx (.eq a b)) : (∀i, b.ContainsVar i -> i ∈ ctx) := by
  cases h; assumption

@[expose] public def Formula.eval (formula: Formula) (hf: formula.Wff ctx) (f: ∀i: ℕ, i ∈ ctx -> ℕ) : Prop :=
  match formula with
  | .false => False
  | .implies a b => a.eval (ctx := ctx) (by cases hf; assumption) f -> b.eval (ctx := ctx) (by cases hf; assumption) f
  | .forall i a => ∀x, a.eval (ctx := i::ctx) (by cases hf; assumption) fun j h =>
    if hj:j = i then x else f j (by cases h; contradiction; assumption)
  | .exists i a => ∃x, a.eval (ctx := i::ctx) (by cases hf; assumption) fun j h =>
    if hj:j = i then x else f j (by cases h; contradiction; assumption)
  | .eq a b => a.eval (fun i ha => by
    apply f i
    apply hf.eq_left
    assumption) = b.eval (fun i ha => by
    apply f i
    apply hf.eq_right
    assumption)

theorem Bool.and_eq_true_iff {x y : Bool} : (x && y) = true ↔ x = true ∧ y = true := by decide +revert

theorem Bool.or_eq_true_iff {x y : Bool} : (x || y) = true ↔ x = true ∨ y = true := by decide +revert

@[expose] public def Term.contains_var (i: Nat) : Term -> Bool
| .zero | .one => false
| .add a b => a.contains_var i || b.contains_var i
| .var j => i == j

public instance instDecidableTContainsVar : Decidable (Term.ContainsVar i term) :=
  decidable_of_bool (term.contains_var i) <| by
    induction term with
    | zero | one => apply Iff.intro nofun nofun
    | add a b iha ihb =>
      apply Iff.trans Bool.or_eq_true_iff
      apply Iff.intro
      · intro h; cases h
        apply Term.ContainsVar.add_l; apply iha.mp; assumption
        apply Term.ContainsVar.add_r; apply ihb.mp; assumption
      · intro h; cases h
        left; apply iha.mpr; assumption
        right; apply ihb.mpr; assumption
    | var =>
      apply beq_iff_eq.trans
      apply Iff.intro
      · intro rfl; apply Term.ContainsVar.var
      · intro h; cases h; rfl

#print axioms instDecidableTContainsVar

@[expose] public def Term.forall_contains_var (f: ℕ -> Bool) : Term -> Bool
| .zero | .one => true
| .add a b => a.forall_contains_var f && b.forall_contains_var f
| .var i => f i

public instance instDecidableForallContainsVar (a: Term) (P: ℕ -> Prop) [DecidablePred P] : Decidable (∀i, a.ContainsVar i -> P i) :=
  decidable_of_bool (a.forall_contains_var (fun i => decide (P i))) <| by
    induction a with
    | zero | one =>
      apply Iff.intro _ (fun _ => rfl)
      nofun
    | add a b iha ihb =>
      apply Iff.trans Bool.and_eq_true_iff
      apply Iff.intro
      · intro ⟨_, _⟩
        intro i h; cases h
        apply iha.mp <;> assumption
        apply ihb.mp <;> assumption
      · intro h; apply And.intro
        · apply iha.mpr; intro i hi
          apply h; apply Term.ContainsVar.add_l
          assumption
        · apply ihb.mpr; intro i hi
          apply h; apply Term.ContainsVar.add_r
          assumption
    | var x =>
      apply Iff.intro
      · intro h i hi; cases hi;
        apply of_decide_eq_true
        assumption
      · intro h; apply decide_eq_true
        apply h; apply Term.ContainsVar.var

#print axioms instDecidableForallContainsVar

@[expose] public def Formula.contains_var (i: Nat) : Formula -> Bool
| .false => .false
| .implies a b => a.contains_var i || b.contains_var i
| .forall _ a | .exists _ a => a.contains_var i
| .eq a b => decide <| a.ContainsVar i ∨ b.ContainsVar i

theorem decide_eq_true_iff {P : Prop} [Decidable P] : decide P = true ↔ P :=
  Iff.intro of_decide_eq_true decide_eq_true

public instance instDecidableFContainsVar : Decidable (Formula.ContainsVar i formula) :=
  decidable_of_bool (formula.contains_var i) <| by
    induction formula with
    | false => apply Iff.intro <;> nofun
    | implies a b iha ihb =>
      apply Iff.trans Bool.or_eq_true_iff
      apply Iff.intro
      · intro h; cases h
        apply Formula.ContainsVar.implies_l; apply iha.mp; assumption
        apply Formula.ContainsVar.implies_r; apply ihb.mp; assumption
      · intro h; cases h
        left; apply iha.mpr; assumption
        right; apply ihb.mpr; assumption
    | eq a b =>
      apply Iff.trans decide_eq_true_iff
      apply Iff.intro
      · intro h; cases h
        apply Formula.ContainsVar.eq_l; assumption
        apply Formula.ContainsVar.eq_r; assumption
      · intro h; cases h
        left; assumption
        right; assumption
    | «forall» j a iha | «exists» j a iha =>
      apply Iff.trans iha
      apply Iff.intro
      · first|apply Formula.ContainsVar.forall|apply Formula.ContainsVar.exists
      · intro h; cases h; assumption

#print axioms instDecidableFContainsVar

@[expose] public def Formula.declares_var (i: Nat) : Formula -> Bool
| .false | .eq _ _ => .false
| .implies a b => a.declares_var i || b.declares_var i
| .forall j a | .exists j a => i == j || a.declares_var i

public instance instDecidableDeclaresVar : Decidable (Formula.DeclaresVar i formula) :=
  decidable_of_bool (formula.declares_var i) <| by
    induction formula with
    | false | eq => apply Iff.intro nofun nofun
    | implies a b iha ihb =>
      apply Iff.trans Bool.or_eq_true_iff
      apply (or_congr iha ihb).trans
      apply Iff.intro
      · intro h; cases h
        apply Formula.DeclaresVar.implies_l; assumption
        apply Formula.DeclaresVar.implies_r; assumption
      · intro h; cases h
        left; assumption
        right; assumption
    | «forall» j a iha | «exists» j a iha =>
      apply Iff.trans Bool.or_eq_true_iff
      apply (or_congr beq_iff_eq iha).trans
      apply Iff.intro
      · intro h; rcases h with rfl | h
        first|apply Formula.DeclaresVar.forall|apply Formula.DeclaresVar.exists
        first|apply Formula.DeclaresVar.forall_body|apply Formula.DeclaresVar.exists_body
        assumption
      · intro h; cases h
        right; assumption
        left; rfl

@[expose] public def mem (a: ℕ) (list: List ℕ) := a ∈ list

public instance : Decidable (mem x list) :=
  decidable_of_bool (list.contains x) <| by
  unfold List.contains
  induction list with
  | nil => apply Iff.intro; nofun; nofun
  | cons a as ih =>
    apply Iff.intro
    · intro h; unfold List.elem at h; cases g:x == a
      rw [g] at h; dsimp at h
      right; apply ih.mp; assumption
      cases eq_of_beq g; left
    · unfold List.elem
      intro h
      split; rfl
      cases h; rename_i h
      rw [beq_self_eq_true'] at h; contradiction
      apply ih.mpr; assumption

@[expose] public def Formula.wff (ctx: List Nat) : Formula -> Bool
| .false => true
| .implies a b => a.wff ctx && b.wff ctx
| .forall i a | .exists i a => decide (¬a.DeclaresVar i ∧ ¬mem i ctx) && a.wff (i::ctx)
| .eq a b => decide <| (∀i, a.ContainsVar i -> mem i ctx) ∧ (∀i, b.ContainsVar i -> mem i ctx)

public instance : Decidable (Formula.Wff ctx formula) :=
  decidable_of_bool (formula.wff ctx) <| by
    induction formula generalizing ctx with
    | false => apply Iff.intro <;> intro; apply Formula.Wff.false; rfl
    | eq a b =>
      apply Iff.trans decide_eq_true_iff
      apply Iff.intro
      intro ⟨_, _⟩; apply Formula.Wff.eq <;> assumption
      intro h; cases h; apply And.intro <;> assumption
    | implies a b iha ihb =>
      apply Iff.trans Bool.and_eq_true_iff
      apply (and_congr iha ihb).trans
      apply Iff.intro
      · intro ⟨_, _⟩
        apply Formula.Wff.implies <;> assumption
      · intro h; cases h; apply And.intro <;> assumption
    | «forall» j a iha | «exists» j a iha =>
      apply Bool.and_eq_true_iff.trans
      apply (and_congr decide_eq_true_iff iha).trans
      apply Iff.intro
      · intro ⟨⟨_, _⟩, _⟩; first|apply Formula.Wff.forall|apply Formula.Wff.exists
        all_goals assumption
      · intro h; cases h; refine ⟨⟨?_, ?_⟩, ?_⟩
        assumption
        assumption
        assumption

@[expose] public def implications (f: Formula) : List Formula -> Formula
| [] => f
| a::as => .implies a (implications f as)


public theorem implications_wff (f: Formula)
  (wff: f.Wff vars)
  (ctx: List Formula)
  (hctx: ∀f ∈ ctx, f.Wff vars) : (implications f ctx).Wff vars := by
  induction ctx generalizing f with
  | nil => assumption
  | cons a as ih =>
    apply Formula.Wff.implies; apply hctx; left;
    apply ih; assumption
    intro f' hf'; apply hctx; right; assumption

public theorem Formula.ctx_eval_faithful
  (f: Formula)
  (wff: f.Wff vars)
  (assignments: ∀i ∈ vars, ℕ)
  (hctx: ∀f ∈ ctx, f.Wff vars)
  (hp: f.Provable vars ctx)
  : (implications f ctx).eval (implications_wff _ wff _ hctx) assignments := by
  induction f generalizing ctx with
  | false =>
    induction ctx with
    | nil =>
      show False
      sorry
    | cons a ctx => sorry
  | implies => sorry
  | «forall» => sorry
  | «exists» => sorry
  | eq => sorry

public theorem Formula.eval_faithful
  (f: Formula)
  (wff: f.Wff [])
  (hp: f.Provable [] [])
  : f.eval wff nofun := by
  apply Formula.ctx_eval_faithful (ctx := []) (vars := []) f wff nofun
  nofun; assumption
