module

public import Math.Data.Finite.Choice
public import Math.Data.Equiv.Fin.Pi
public import Math.Data.Equiv.Basic
public import Math.Data.Finite.Dependent

namespace Math

public def congr_pi
  {α α': Type*} [Finite α'] [DecidableEq α']
  {β: α-> Type*} {β': α'-> Type*}
  (f: α' ≃ α)
  (g: ∀a, Bijection (β (f a)) (β' a)) : Bijection (∀i, β i) (∀i, β' i) where
  toFun x i := g _ (x (f i))
  injective := by
    intro x y h; replace h := congrFun h; dsimp at h
    ext i
    rw [←f.symm_apply i]
    apply (g _).inj
    apply h
  surjective x := by
    have ⟨y, hy⟩ := Finite.choice (fun i => (g i).surj (x i))
    exists fun i => cast (by simp) (y (f.symm i))
    ext i; dsimp
    rw [show cast _ (y (f.symm (f i))) = y i from ?_, hy]
    apply eq_of_heq; apply (cast_heq _ _).trans
    congr; simp

variable {ι: Type*} {α: ι -> Type*} [DecidableEq ι]

namespace Fintype

variable [fi: Fintype ι] [fa: ∀i, Fintype (α i)]

public def pi : Squash (FiniteEncoder (∀i, α i) (∏i, card (α i))) :=
    fi.toPre.recOnSubsingleton fun fi =>
    (choose_squash (fun i => (fa (fi.toEquiv i)).toPre))
      |>.recOnSubsingleton fun fa =>
      Squash.mk <|
      let bij : Bijection (Fin (∏i, card (α i))) (∀i, α i) :=
        Equiv.fin_cast (by apply prod_eqv) |>.toBijection.trans
        (Equiv.finPi (card ι) (fun i => card (α (fi.toEquiv i)))).toBijection
        |>.trans (congr_pi fi.toEquiv.symm (fun i => cast (by simp) (fa (fi.toEquiv.symm i)).toBijection))
      match Selection.select (fun i => card (α (fi.toEquiv i))) with
      | .all_eq c heq =>
        if hinv:fi.HasInv ∧ ∀i, FiniteEncoder.HasInv (fa i) then
          .hasInv <|
            Equiv.fin_cast (by apply prod_eqv) |>.trans
              (Equiv.finPi (card ι) (fun i => card (α (fi.toEquiv i))))
              |>.trans (Equiv.congr_pi (fi.toEquiv' hinv.left) (fun i =>
              cast (by
                congr 2
                cases fi; nomatch hinv.left
                rfl) <| (fa i).toEquiv' (hinv.right _)))
        else
          .noInv bij
      | .has_ne => .noInv bij

public instance [fi: Fintype ι] [fa: ∀i, Fintype (α i)] : Fintype (∀i, α i) where
  card := ∏i, card (α i)
  toPre := pi

end Fintype

namespace Finite

public instance [fi: Finite ι] [fa: ∀i, Finite (α i)] : Finite (∀i, α i) := by
  let _x := fi
  induction fi with | _ ci fi =>
  replace fi := (FiniteEncoder.noInv fi).toEquiv
  have ⟨ca, f⟩ := Finite.choice (α := fun _ => ℕ) (P := fun i a => Nonempty (Bijection (Fin a) (α (fi i)))) ?_
  replace ⟨f⟩ := Finite.choose f
  exists ∏i, ca i
  refine (Equiv.finPi ci (fun i => ca i)).toBijection
      |>.trans (congr_pi fi.symm (fun i => cast (by simp) (f (fi.symm i))))
  intro i
  obtain ⟨c, hc⟩ := fa (fi i)
  exists c
  exact ⟨hc⟩

end Finite
