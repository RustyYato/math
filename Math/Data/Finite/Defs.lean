module

public import Math.Data.Bijection.Basic
public import Math.Data.Equiv.Basic
public import Math.Data.Equiv.Ext
public import Math.Data.Equiv.Fin.Basic
public import Math.Tactic.Basic
public import Math.Data.Nat.Find
public import Math.Logic.LEM

import Math.Data.List.Defs
import Math.Data.Embedding.Basic

namespace Math

public inductive FiniteEncoder (α: Type*) (card: ℕ) where
| noInv (bij: Bijection (Fin card) α)
| hasInv (eqv: (Fin card) ≃ α)

public class FiniteEncodable (α: Type*) where
  card: ℕ
  toPre: FiniteEncoder α card

public class Fintype (α: Type*) where
  card: ℕ
  toPre: Squash (FiniteEncoder α card)

public class inductive Finite (α: Type*) : Prop where
| intro (card: ℕ) (toBijection: Bijection (Fin card) α)

public class Infinite (α: Type*) : Prop where
  notFinite: ¬Finite α

namespace FiniteEncoder

@[expose] public def toBijection : FiniteEncoder α c -> Bijection (Fin c) α
| .noInv f => f
| .hasInv f => f.toBijection

@[expose] public def toEquiv [DecidableEq α] : FiniteEncoder α c -> Fin c ≃ α
| .hasInv f => f
| .noInv f =>
  let inv (a: α) : { x: Fin c // f x = a } :=
  have h : ∃i, ∃h: i < c, f ⟨i, h⟩ = a := by
    have ⟨i, hi⟩  := f.surj a
    exists i.val
    exists i.isLt
  {
    val := {
      val := Nat.findP h
      isLt := (Nat.findP_spec h).1
    }
    property := (Nat.findP_spec h).2
  }
  {
    toFun := f
    invFun a := inv a
    leftInv a := by
      dsimp; rw [(inv _).property]
    rightInv a := by
      dsimp; apply f.inj
      rw [(inv _).property]
  }

public def erase (f: Bijection (Fin (n + 1)) β) (i: Fin (n + 1)) : Bijection (Fin n) { x // x ≠ f i } where
  toFun j :=
    if h:j.val < i.val then
    {
      val := f j.castSucc
      property := by
        intro g; replace g := f.inj g
        rw [←g] at h
        exact Nat.lt_irrefl _ h
    }
    else
    {
      val := f j.succ
      property := by
        intro g; replace g := f.inj g
        apply h; rw [←g]; apply Nat.lt_succ_self
    }
  injective := by
    intro j k h; dsimp at h
    split at h <;> split at h <;> rename_i h₀ h₁
    all_goals replace h := f.inj (Subtype.mk.inj h)
    · exact Fin.castSucc_inj.mp h
    · replace h := congrArg Fin.val h
      dsimp at h; omega
    · replace h := congrArg Fin.val h
      dsimp at h; omega
    · exact Fin.succ_inj.mp h
  surjective := by
    intro ⟨x, hx⟩; dsimp
    have ⟨j, hj⟩ := f.surj x
    subst x; replace hx := f.inj.ne_iff.mp hx.symm
    by_cases h:j.val < i.val
    exists ⟨j.val, by omega⟩
    simp [h]
    exists ⟨j.val - 1, by omega⟩
    rw [dite_eq_right]; simp; congr; omega
    simp; omega

public theorem card_le_of_emb (a: FiniteEncoder α ac) (b: FiniteEncoder β bc) (f: α ↪ β) : ac ≤ bc := by
  replace a := a.toBijection
  replace b := b.toBijection
  induction ac generalizing bc α β with
  | zero => apply Nat.zero_le
  | succ ac ih =>
    cases bc with
    | zero => nomatch b.surj (f (a 0))
    | succ bc =>
      apply Nat.succ_le_succ
      have ⟨i, hb'⟩ := b.surj (f (a 0))
      replace ih := @ih { x // x ≠ a 0 } { x // x ≠ b i } bc
      apply ih _ (erase a 0) (erase b i)
      exact {
        toFun x := {
          val := f x.val
          property := by
            intro g
            exact x.property (f.inj (g.trans hb'))
        }
        injective := by
          intro ⟨x, hx⟩ ⟨y, hy⟩ h
          have := f.inj (Subtype.mk.inj h)
          congr
      }

public theorem card_eq (a: FiniteEncoder α ac) (b: FiniteEncoder α bc) : ac = bc := by
  apply Nat.le_antisymm
  apply card_le_of_emb a b
  apply Embedding.id
  apply card_le_of_emb b a
  apply Embedding.id

public theorem card_eq' (a: Nonempty (FiniteEncoder α ac)) (b: Nonempty (FiniteEncoder α bc)) : ac = bc := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b; apply card_eq <;> assumption

public inductive HasInv : FiniteEncoder α n -> Prop
| intro (f) : HasInv (.hasInv f)

@[expose] public def toEquiv' (p: FiniteEncoder α n) (h: HasInv p) : Fin n ≃ α :=
  match p, h with
  | .hasInv h, _ => h

public def has_inv : FiniteEncoder α n -> Bool
| .noInv _ => false
| .hasInv _ => true

public instance : Decidable (HasInv p) :=
  decidable_of_bool p.has_inv <| by
    cases p
    apply Iff.intro
    nofun; nofun
    apply Iff.intro <;> intro
    apply HasInv.intro
    rfl

end FiniteEncoder

namespace FiniteEncodable

@[expose] public def toBijection (α: Type*) [f: FiniteEncodable α] : Bijection (Fin (card α)) α :=
  f.toPre.toBijection
@[expose] public def toEquiv (α: Type*) [DecidableEq α] [f: FiniteEncodable α] : Fin (card α) ≃ α :=
  f.toPre.toEquiv

@[expose, instance_reducible] public def ofEquivFin (f: Fin n ≃ β) : FiniteEncodable β where
  card := n
  toPre := .hasInv f
@[expose, instance_reducible] public def ofBijectionFin (f: Bijection (Fin n) β) : FiniteEncodable β where
  card := n
  toPre := .noInv f

public instance : FiniteEncodable (Fin n) := ofEquivFin (Equiv.id _)
public instance instUnique [Inhabited α] [Subsingleton α] : FiniteEncodable α :=
  ofEquivFin (n := 1) {
    toFun _ := default
    invFun _ := ⟨0, by decide⟩
    leftInv _ := Subsingleton.allEq _ _
    rightInv x := by
      obtain ⟨x, xLt⟩ := x
      match x with
      | 0 => rfl
      | x + 1 => nomatch (Nat.lt_of_succ_lt_succ xLt)
  }
public instance instEmpty [IsEmpty α] : FiniteEncodable α :=
  ofEquivFin (n := 0) {
    toFun := elim_empty
    invFun := elim_empty
    leftInv := rec_elim_empty
    rightInv := rec_elim_empty
  }

public instance : FiniteEncodable Bool := ofEquivFin (n := 2) {
  toFun
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨n + 2, h⟩ => nomatch (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))
  invFun
  | false => ⟨0, by decide⟩
  | true => ⟨1, by decide⟩
  leftInv b := by cases b <;> rfl
  rightInv x := by
    obtain ⟨x, xLt⟩ := x
    match x with
    | 0 | 1 => rfl
    | x + 2 => nomatch (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ xLt))
}

@[expose, instance_reducible] public def ofEquiv [ft: FiniteEncodable α] (f: α ≃ β) : FiniteEncodable β where
  card := ft.card
  toPre :=
    let bij (g: Bijection (Fin ft.card) α) := (g.trans {
      toFun := f
      injective := f.inj
      surjective := f.surj
    })
    match ft.toPre with
      | .noInv g => .noInv (bij g)
      | .hasInv g => .hasInv (f.comp g)

@[expose, instance_reducible] public def ofBijection [ft: FiniteEncodable α] (f: Bijection α β) : FiniteEncodable β where
  card := ft.card
  toPre := .noInv (f.comp ft.toPre.toBijection)

public instance : FiniteEncodable Prop :=
  ofBijection (α := Bool) {
    toFun b := b
    injective a b h := by simpa using h
    surjective := by
      intro P; classical
      exists decide P
      simp
  }

public instance [fa: FiniteEncodable α] : FiniteEncodable (Option α) where
  card := card α + 1
  toPre := match fa.toPre with
    | .hasInv ra =>
      .hasInv <| (Equiv.congr_option ra).comp Equiv.fin_succ
    | .noInv ra =>
      .noInv <| (Bijection.congr_option ra).comp Equiv.fin_succ.toBijection

public instance [fa: FiniteEncodable α] [fb: FiniteEncodable β] : FiniteEncodable (α ⊕ β) where
  card := card α + card β
  toPre := match fa.toPre, fb.toPre with
    | .hasInv ra, .hasInv rb =>
      .hasInv <| (Equiv.congr_sum ra rb).comp (Equiv.finSum _ _)
    | _, _ =>
      let ra := fa.toBijection
      let rb := fb.toBijection
      .noInv <| (Bijection.congr_sum ra rb).comp (Equiv.finSum _ _).toBijection

public instance [fα: FiniteEncodable α] [fβ: FiniteEncodable β] : FiniteEncodable (α × β) where
  card := card α * card β
  toPre := match fα.toPre, fβ.toPre with
    | .hasInv ra, .hasInv rb =>
      .hasInv <| (Equiv.congr_prod ra rb).comp (Equiv.finProd _ _)
    | _, _ =>
      let ra := fα.toPre.toBijection
      let rb := fβ.toPre.toBijection
      .noInv <| (Bijection.congr_prod ra rb).comp (Equiv.finProd _ _).toBijection

end FiniteEncodable

namespace Fintype

public instance : Subsingleton (Fintype α) where
  allEq a b := by
    obtain ⟨a, pa⟩ := a
    obtain ⟨b, pb⟩ := b
    induction pa using Quotient.ind with | _ pa =>
    induction pb using Quotient.ind with | _ pb =>
    cases pa.card_eq pb
    congr 1; apply Subsingleton.allEq

public theorem card_le_of_embed [fa: Fintype α] [fb: Fintype β] (h: α ↪ β) : card α ≤ card β := by
  obtain ⟨ca, fa⟩ := fa
  obtain ⟨cb, fb⟩ := fb
  induction fa using Squash.ind with | _ fa =>
  induction fb using Squash.ind with | _ fb =>
  apply FiniteEncoder.card_le_of_emb <;> assumption

@[expose, instance_reducible]
public def ofEncoding (α: Type*) [f: FiniteEncodable α] : Fintype α where
  card := f.card
  toPre := .mk f.toPre

@[expose, elab_as_elim]
public def recOnSubsingleton (α: Type*)
  {motive: Fintype α -> Sort*}
  [∀i, Subsingleton (motive i)] [ft: Fintype α]
  (f: ∀_ft: FiniteEncodable α, motive (ofEncoding α))
  : motive ft :=
  let ⟨c, p⟩ := ft
  p.recOnSubsingleton fun p => f {
    card := c
    toPre := p
  }

@[elab_as_elim]
public theorem ind' (ft: Fintype α)
  {motive: Fintype α -> Prop}
  (f: ∀_ft: FiniteEncodable α, motive (ofEncoding α))
  : motive ft := recOnSubsingleton (motive := motive) α f

public def encoding (α: Type*) [Fintype α] : Squash (FiniteEncodable α) :=
  recOnSubsingleton α Squash.mk

public theorem nonempty_encoding (α: Type*) [ft: Fintype α] : Nonempty (FiniteEncodable α) := by
  induction ft using ind'; exact ⟨inferInstance⟩

@[expose]
public def lift (α: Type*)
  {β: Type*}
  [Subsingleton β] [ft: Fintype α]
  (f: FiniteEncodable α -> β) : β :=
  let ⟨c, p⟩ := ft
  p.recOnSubsingleton fun p => f {
    card := c
    toPre := p
  }

public def toBijection (α: Type*) [f: Fintype α] : Squash (Bijection (Fin (card α)) α) :=
  recOnSubsingleton α (motive := fun _ => Squash (Bijection (Fin _) _))
    (fun f => Squash.mk f.toPre.toBijection)
public def toEquiv (α: Type*) [DecidableEq α] [f: Fintype α] : Squash (Fin (card α) ≃ α) :=
  recOnSubsingleton α (motive := fun _ => Squash ((Fin _) ≃ _))
    (fun f => Squash.mk f.toPre.toEquiv)

@[expose, instance_reducible] public def ofEquivFin (f: Fin n ≃ β) : Fintype β where
  card := n
  toPre := .mk <| .hasInv f
@[expose, instance_reducible] public def ofBijectionFin (f: Bijection (Fin n) β) : Fintype β where
  card := n
  toPre := .mk <| .noInv f

public instance : Fintype (Fin n) := .ofEncoding _
public instance : Fintype Unit := .ofEncoding _
public instance : Fintype PUnit := .ofEncoding _
public instance : Fintype Bool := .ofEncoding _
public instance : Fintype Prop := .ofEncoding _
public instance [IsEmpty α] : Fintype α := .ofEncoding _

@[simp] public theorem card_fin {ft: Fintype (Fin n)}: ft.card = n := by
  rw [Subsingleton.allEq ft instFin]; rfl
@[simp] public theorem card_unit {ft: Fintype Unit}: ft.card = 1 := by
  rw [Subsingleton.allEq ft instUnit]; rfl
@[simp] public theorem card_punit {ft: Fintype PUnit}: ft.card = 1 := by
  rw [Subsingleton.allEq ft instPUnit]; rfl
@[simp] public theorem card_bool {ft: Fintype Bool}: ft.card = 2 := by
  rw [Subsingleton.allEq ft instBool]; rfl
@[simp] public theorem card_prop {ft: Fintype Prop}: ft.card = 2 := by
  rw [Subsingleton.allEq ft instProp]; rfl

@[expose, instance_reducible] public def ofEquiv [ft: Fintype α] (f: α ≃ β) : Fintype β :=
  lift α fun _ =>
    let _ := FiniteEncodable.ofEquiv f
    ofEncoding _

@[expose, instance_reducible] public def ofBijection [ft: Fintype α] (f: Bijection α β) : Fintype β :=
  lift α fun _ =>
    let _ := FiniteEncodable.ofBijection f
    ofEncoding _

public instance [fα: Fintype α] : Fintype (Option α) where
  card := card α + 1
  toPre := fα.toPre.recOnSubsingleton fun ra =>
      let := FiniteEncodable.mk _ ra
      (ofEncoding _).toPre

public instance [fα: Fintype α] [fβ: Fintype β] : Fintype (α ⊕ β) where
  card := card α + card β
  toPre := fα.toPre.recOnSubsingleton fun ra =>
      fβ.toPre.recOnSubsingleton fun rb =>
      let := FiniteEncodable.mk _ ra
      let := FiniteEncodable.mk _ rb
      (ofEncoding _).toPre

public instance [fα: Fintype α] [fβ: Fintype β] : Fintype (α × β) where
  card := card α * card β
  toPre := fα.toPre.recOnSubsingleton fun ra =>
      fβ.toPre.recOnSubsingleton fun rb =>
      let := FiniteEncodable.mk _ ra
      let := FiniteEncodable.mk _ rb
      (ofEncoding _).toPre

def fin_succ (n: ℕ) : Fin n ↪ Fin (n + 1) where
  toFun := Fin.succ
  injective {_ _} := Fin.succ_inj.mp

def fin_erase {n: ℕ} (i: Fin (n + 1)) : Fin n ↪ Fin (n + 1) where
  toFun j := if j.val < i.val then
    j.castSucc
  else
    j.succ
  injective {x y} h := by
    dsimp at h; split at h <;> split at h <;> rename_i h₀ h₁
    · exact Fin.castSucc_inj.mp h
    · have := congrArg Fin.val h
      dsimp at this
      rw [this] at h₀
      nomatch Nat.lt_asymm (Nat.lt_of_lt_of_le h₀ (Nat.le_of_not_lt h₁)) (Nat.lt_succ_self _)
    · have := congrArg Fin.val h
      dsimp at this
      rw [←this] at h₁
      nomatch Nat.lt_asymm (Nat.lt_of_lt_of_le h₁ (Nat.le_of_not_lt h₀)) (Nat.lt_succ_self _)
    · exact Fin.succ_inj.mp h

theorem apply_fin_erase (i: Fin (n + 1)) (j: Fin n) :
  fin_erase i j = (if j.val < i.val then
    j.castSucc
  else
    j.succ) := rfl

theorem foldr_congr (f g: Fin n -> α -> α) (h: ∀i a, f i a = g i a) :
  Fin.foldr _ f a = Fin.foldr _ g a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldr_succ, Fin.foldr_succ]
    rw [h, ih]
    intro i a; apply h

theorem extract
  (f: ι -> α -> α)
  (g: Fin (n + 1) -> ι)
  (hf: ∀(i j: ι) (a: α), f i (f j a) = f j (f i a))
  (i: Fin (n + 1))
  (a: α) : Fin.foldr _ (fun j => f (g j)) a = f (g i) (Fin.foldr _ (fun j => f (g.comp (fin_erase i) j)) a) := by
  induction n with
  | zero =>
    rw [Fin.foldr_succ, Fin.foldr_zero, Fin.foldr_zero]
    match i with
    | ⟨0, _⟩ => rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [Fin.foldr_succ]; rfl
    | succ i =>
      rw [Fin.foldr_succ, ih _ i]; clear ih
      rw [hf]; congr 1
      rw [Fin.foldr_succ]; dsimp
      rw [apply_fin_erase, ite_eq_left]
      dsimp; congr 1
      apply foldr_congr
      · intro j a
        simp only [apply_fin_erase, Fin.succ, Nat.succ_lt_succ_iff]
        split <;> rfl
      apply Nat.zero_lt_succ

def FiniteEncoder.fold (f: ι -> α -> α) (_hf: ∀(i j: ι) (a: α), f i (f j a) = f j (f i a)) (a: α) (pt: FiniteEncoder ι n) : α :=
  Fin.foldr _ (fun i => f (pt.toBijection i)) a

public def fold {ι α: Type*} [ft: Fintype ι] (f: ι -> α -> α) (hf: ∀(i j: ι) (a: α), f i (f j a) = f j (f i a)) : α -> α :=
  fun a => ft.toPre.liftOn (FiniteEncoder.fold f hf a) <| by
    obtain ⟨card, ft⟩ := ft
    dsimp
    intro g₀ g₁ h; clear h
    unfold FiniteEncoder.fold
    obtain ⟨f₀, hf₀⟩ := g₀.toBijection
    obtain ⟨f₁, hf₁⟩ := g₁.toBijection
    show Fin.foldr _ (fun i => f (f₀ i)) a = Fin.foldr _ (fun i => f (f₁ i)) a
    clear g₀ g₁
    have h : ∀x, (∃i, f₀ i = x) ↔ (∃i, f₁ i = x) := by
      intro x; apply Iff.intro <;> intro
      apply hf₁
      apply hf₀
    clear hf₀ hf₁ ft
    induction card with
    | zero => rw [Fin.foldr_zero, Fin.foldr_zero]
    | succ card ih =>
      rw [Fin.foldr_succ]
      have ⟨i, hi⟩ := (h (f₀ 0)).mp ⟨0, rfl⟩
      replace ih := ih (f₀.comp (fin_succ _)) (f₁.comp (fin_erase i))
      rw [extract f f₁ hf i]
      rw [hi]; congr 1
      apply ih
      intro x; clear ih
      apply Iff.intro
      · intro ⟨j, hj⟩
        have ⟨k, hk⟩ := (h x).mp ⟨_, hj⟩
        subst x
        dsimp at hk
        by_cases hk':k.val < i
        exists ⟨k, ?_⟩
        apply Nat.lt_of_lt_of_le hk'
        apply Nat.le_of_lt_succ i.isLt
        dsimp; rw [apply_fin_erase, ite_eq_left]
        assumption
        assumption
        replace hk'' := Nat.le_of_not_lt hk'
        replace hk'' := Nat.lt_of_le_of_ne hk'' <| by
          intro h
          cases Fin.val_inj.mp h
          rw [hk] at hi
          nomatch (f₀.inj hi)
        exists k.pred (by intro rfl; contradiction)
        dsimp; rw [apply_fin_erase, ite_eq_right]
        rw [Fin.succ_pred]
        assumption
        apply Nat.not_lt_of_le
        dsimp
        apply Nat.le_pred_of_lt
        assumption
      · intro ⟨j, hj⟩
        have ⟨k, hk⟩ := (h x).mpr ⟨fin_erase i j, hj⟩
        subst hk
        cases k using Fin.cases with
        | zero =>
          rw [←hj] at hi
          replace hi := f₁.inj hi
          rw [apply_fin_erase] at hi
          split at hi <;> rename_i h
          subst i; nomatch Nat.lt_irrefl _ h
          subst i; nomatch h (Nat.lt_succ_self _)
        | succ k => exists k

public theorem fold_bij {ι ι' α: Type*} {ft: Fintype ι} [ft': Fintype ι'] (f: ι -> α -> α) (hf: ∀(i j: ι) (a: α), f i (f j a) = f j (f i a)) (bij: Bijection ι' ι) (a: α) :
  fold f hf a = fold (fun i => f (bij i)) (by
  intro i j a; rw [hf]) a := by
  unfold fold
  obtain ⟨n, ft⟩ := ft
  obtain ⟨m, ft'⟩ := ft'
  induction ft using Squash.ind with | _ ft =>
  induction ft' using Squash.ind with | _ ft' =>
  change FiniteEncoder.fold _ _ _ _ = FiniteEncoder.fold (f ∘ bij) _ _ _
  cases ft.card_eq (.noInv (bij.comp ft'.toBijection))
  unfold FiniteEncoder.fold
  obtain ⟨f₀, hf₀⟩ := ft.toBijection
  obtain ⟨f₁, hf₁⟩ := ft'.toBijection
  change Fin.foldr _ (fun i => f (f₀ i)) _ = Fin.foldr _ (fun i => f (bij (f₁ i))) _
  have h : ∀x, (∃i, f₀ i = bij x) ↔ (∃i, f₁ i = x) := by
    intro x; apply Iff.intro <;> intro
    apply hf₁
    apply hf₀
  clear hf₀ hf₁ ft ft'
  induction n with
  | zero => rw [Fin.foldr_zero, Fin.foldr_zero]
  | succ card ih =>
    rw [Fin.foldr_succ]
    have ⟨x, hx⟩ := bij.surj (f₀ 0)
    obtain ⟨i, rfl⟩ := (h _).mp ⟨0, hx.symm⟩
    rw [extract (fun i => f (bij i)) f₁ (by intros; apply hf) i]
    rw [hx]; congr 1
    replace ih := ih (f₀.comp (fin_succ _)) (f₁.comp (fin_erase i))
    apply ih
    intro x; clear ih
    apply Iff.intro
    · intro ⟨j, hj⟩
      have ⟨k, hk⟩ := (h x).mp ⟨_, hj⟩
      subst x
      by_cases hk':k.val < i
      exists ⟨k, ?_⟩
      apply Nat.lt_of_lt_of_le hk'
      apply Nat.le_of_lt_succ i.isLt
      dsimp; rw [apply_fin_erase, ite_eq_left]
      rfl
      assumption
      replace hk'' := Nat.le_of_not_lt hk'
      replace hk'' := Nat.lt_of_le_of_ne hk'' <| by
        intro h
        cases Fin.val_inj.mp h
        rw [←hj] at hx
        nomatch f₀.inj hx
      exists k.pred (by intro rfl; contradiction)
      dsimp; rw [apply_fin_erase, ite_eq_right]
      rw [Fin.succ_pred]
      apply Nat.not_lt_of_le
      dsimp
      apply Nat.le_pred_of_lt
      assumption
    · intro ⟨j, hj⟩
      have ⟨k, hk⟩ := (h x).mpr ⟨fin_erase i j, hj⟩
      subst x
      cases k using Fin.cases with
      | zero =>
        rw [hk] at hx
        replace hi := f₁.inj (bij.inj hx)
        rw [apply_fin_erase] at hi
        split at hi <;> rename_i h
        subst i; nomatch Nat.lt_irrefl _ h
        subst i; nomatch h (Nat.lt_succ_self _)
      | succ k => exists k

public theorem fold_eqv {ι ι' α: Type*} {ft: Fintype ι} [ft': Fintype ι'] (f: ι -> α -> α) (hf: ∀(i j: ι) (a: α), f i (f j a) = f j (f i a)) (eqv: ι ≃ ι') (a: α) :
  fold f hf a = fold (fun i => f (eqv.symm i)) (by
  intro i j a; rw [hf]) a :=
  fold_bij (bij := eqv.symm.toBijection) _ _ _

public theorem fold_zero (f: Fin 0 -> α -> α) (a: α) :
  fold f nofun a = a := by rfl
public theorem fold_succ (f: Fin (n + 1) -> α -> α) (hf: ∀(i j: Fin (n + 1)) (a: α), f i (f j a) = f j (f i a)) (a: α) :
  fold f hf a = f 0 (fold (fun i: Fin n => f i.succ) (by intros; rw [hf]) a) := by
  show Fin.foldr (n + 1) _ _ = _
  rw [Fin.foldr_succ]; rfl
public theorem fold_succ_last (f: Fin (n + 1) -> α -> α) (hf: ∀(i j: Fin (n + 1)) (a: α), f i (f j a) = f j (f i a)) (a: α) :
  fold f hf a = f (Fin.last _) (fold (fun i: Fin n => f i.castSucc) (by intros; rw [hf]) a) := by
  let eqv {n: ℕ} : Fin n ≃ Fin n := {
    toFun := Fin.rev
    invFun := Fin.rev
    leftInv := Fin.rev_rev
    rightInv := Fin.rev_rev
  }
  rw  [fold_eqv (eqv := eqv), fold_succ]
  congr 1; rw [fold_eqv (eqv := eqv)]
  congr; ext i; iterate 2 rw [show (eqv.symm: Fin _ -> Fin _) = Fin.rev from rfl]
  congr; rw [Fin.rev_succ, Fin.rev_rev]

public def any [Fintype ι] (f: ι -> Bool) : Bool :=
  fold (fun i acc => acc || f i) (by
    intro i j a;
    cases f i <;> cases f j <;> cases a <;> rfl) false
public def all [Fintype ι] (f: ι -> Bool) : Bool :=
  fold (fun i acc => acc && f i) (by
    intro i j a;
    cases f i <;> cases f j <;> cases a <;> rfl) true

theorem Bool.or_eq_true_iff {x y : Bool} : (x || y) = true ↔ x = true ∨ y = true := by decide +revert

theorem any_spec' (f: Fin n -> Bool) : any f ↔ ∃i, f i := by
  unfold any
  induction n with
  | zero =>
    rw [fold_zero]
    apply Iff.intro nofun nofun
  | succ n ih =>
    rw [fold_succ]
    apply Bool.or_eq_true_iff.trans
    apply (or_congr_left (ih _)).trans
    apply Iff.intro
    · intro h
      rcases h with ⟨i, hi⟩ | h
      exists i.succ
      exists 0
    · intro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => right; assumption
      | succ i => left; exists i
public theorem any_spec [ft: Fintype ι] (f: ι -> Bool) : any f ↔ ∃i, f i := by
  obtain ⟨n, pt⟩ := ft
  induction pt using Squash.ind with | _ pt =>
  unfold any
  rw [fold_bij (bij := pt.toBijection)]
  apply (any_spec' _).trans
  apply Iff.intro
  · intro ⟨i, hi⟩
    exists pt.toBijection i
  · intro ⟨i, hi⟩
    obtain ⟨i, rfl⟩ := pt.toBijection.surj i
    exists i
theorem all_spec' (f: Fin n -> Bool) : all f ↔ ∀i, f i := by
  unfold all
  induction n with
  | zero =>
    rw [fold_zero]
    apply Iff.intro
    intro _ i; exact i.elim0
    intro
    rfl
  | succ n ih =>
    rw [fold_succ]
    apply Bool.and_eq_true_iff.trans
    apply (and_congr_left (fun _ => ih _)).trans
    apply Iff.intro
    · intro ⟨h₁, h₀⟩ i
      cases i using Fin.cases with
      | zero => assumption
      | succ _ => apply h₁
    · intro h
      apply And.intro
      intro; apply h
      apply h
public theorem all_spec [ft: Fintype ι] (f: ι -> Bool) : all f ↔ ∀i, f i := by
  obtain ⟨n, pt⟩ := ft
  induction pt using Squash.ind with | _ pt =>
  unfold all
  rw [fold_bij (bij := pt.toBijection)]
  apply (all_spec' _).trans
  apply Iff.intro
  · intro h i
    obtain ⟨i, rfl⟩ := pt.toBijection.surj i
    apply h
  · intro h i; apply h

public instance [Fintype ι] {P: ι -> Prop} [DecidablePred P] : Decidable (∃i, P i) :=
  decidable_of_bool (any (fun i => decide (P i))) <| by
    apply Iff.trans (any_spec _)
    apply exists_congr
    intro; apply decide_eq_true_iff

public instance [Fintype ι] {P: ι -> Prop} [DecidablePred P] : Decidable (∀i, P i) :=
  decidable_of_bool (all (fun i => decide (P i))) <| by
    apply Iff.trans (all_spec _)
    apply forall_congr'
    intro; apply decide_eq_true_iff

end Fintype

namespace Finite

public theorem ofBijection [ft: Finite α] (f: Bijection α β) : Finite β := by
  obtain ⟨c, bij⟩ := ft
  refine ⟨c, ?_⟩
  exact f.comp bij
public theorem ofEquiv [ft: Finite α] (f: α ≃ β) : Finite β :=
  ofBijection {
    toFun := f.toFun
    injective := f.rightInv.injective
    surjective := f.symm.rightInv.surjective
  }

public instance [h: Fintype α] : Finite α :=
  h.toPre.recOnSubsingleton fun p => ⟨_, p.toBijection⟩

public instance [fα: Finite α] : Finite (Option α) := by
  obtain ⟨card, bij⟩ := fα
  exists card + 1
  exact (Bijection.congr_option bij).comp Equiv.fin_succ.toBijection
public instance [fα: Finite α] [fβ: Finite β] : Finite (α ⊕ β) := by
  obtain ⟨ca, ra⟩ := fα
  obtain ⟨cb, rb⟩ := fβ
  exists ca + cb
  exact (Bijection.congr_sum ra rb).comp (Equiv.finSum _ _).toBijection
public instance [fα: Finite α] [fβ: Finite β] : Finite (α × β) := by
  obtain ⟨ca, ra⟩ := fα
  obtain ⟨cb, rb⟩ := fβ
  exists ca * cb
  exact (Bijection.congr_prod ra rb).comp (Equiv.finProd _ _).toBijection

theorem fin_em_exists (P: Fin n -> Prop) [ExcludedMiddlePred P] : ExcludedMiddle (∃i, P i) where
  excluded_middle := by
    induction n with
    | zero => right; nofun
    | succ n ih =>
      rcases em (P ⟨0, Nat.zero_lt_succ _⟩) with h₀ | h₀
      left; exact ⟨_, h₀⟩
      rcases ih (fun i => P i.succ) with ⟨i, h₁⟩ | h₁
      left; exact ⟨_, h₁⟩
      right; intro ⟨i, h⟩
      match i with
      | ⟨0, _⟩ => contradiction
      | ⟨i + 1, h⟩ => apply h₁; exists ⟨i, Nat.lt_of_succ_lt_succ h⟩

public instance [ft: Finite ι] {P: ι -> Prop} [ExcludedMiddlePred P] : ExcludedMiddle (∃i, P i) where
  excluded_middle := by
    obtain ⟨card, bij⟩ := ft
    have := fin_em_exists (fun i => P (bij i))
    rcases em (∃i, P (bij i)) with ⟨i, h⟩ | h
    · left; exists (bij i)
    · right
      intro ⟨i, hi⟩
      obtain ⟨i, rfl⟩ := bij.surj i
      exact h ⟨_, hi⟩

public instance [ft: Finite ι] {P: ι -> Prop} [ExcludedMiddlePred P] : ExcludedMiddle (∀i, P i) :=
  inferInstance

public instance [h: Finite α] : ExcludedMiddle (Finite α) where
  excluded_middle := .inl h

public theorem of_list [ExcludedMiddleEq α] {xs: List α} (h: ∀a, a ∈ xs) : Finite α := by
  have ⟨as, _, mem, nodup⟩ := List.exists_nodup_sublist xs
  refine ⟨as.length, {
    toFun x := as[x]
    injective := by
      intro a b h; ext
      exact nodup.getElem_inj.mp h
    surjective x := by
      have ⟨i, hi, h⟩:= List.mem_iff_getElem.mp (mem _ (h x))
      exists ⟨i, hi⟩
  }⟩

public theorem exists_fintype (α: Type*) [h: Finite α] : Nonempty (Fintype α) :=
  match h with
  | .intro card bij => ⟨card, Squash.mk (.noInv bij)⟩

end Finite

namespace Infinite

public instance [h: Infinite α] : ExcludedMiddle (Finite α) where
  excluded_middle := .inr h.notFinite

end Infinite

namespace FiniteEncodable

public scoped instance [FiniteEncodable ι] : Fintype ι := .ofEncoding _

end FiniteEncodable

public theorem finite_iff_nonempty_fintype : Finite α ↔ Nonempty (Fintype α) where
  mp h := by
    induction h with
    | _ c bij =>
    exact ⟨c, Squash.mk (.noInv bij)⟩
  mpr h := by
    obtain ⟨c, h⟩ := h
    induction h using Squash.ind with | _ h =>
    exact ⟨_, h.toBijection⟩
