module

public import Oka.AdicByIdeal

/-! Every coefficient of the comparison has the same intrinsic description, independent of generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable {z w t : Coeff S ⊤}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (l : List (Coeff S ⊤))
variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (I : Ideal (Coeff S ⊤)) (hi : ideal l = I)


omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem same_power (D : Thickening S B) {m : List (Coeff S ⊤)} (e : ideal l = ideal m) (n : ℕ) :
    ideal (mixed l n) = ideal (mixed m n) := by
  let _ := ring D
  exact (generated_mixed l n).trans ((congrArg (· ^ n) e).trans (generated_mixed m n).symm)

theorem presentedEquiv_apply (n : ℕ) :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p (Parameter.image u M q)
    let _ := scalarTower D c p (Parameter.image u M q)
    ∀ (x : AdicCompletion I (E u q c p M)) (y : E u q c p M), x.val n = Submodule.Quotient.mk y →
      (presentedEquiv u M q c p l a b hf hM I hi x).val n = toCut u q c p M (mixed l n) y := by
  subst I
  let _ := ring D
  let _ := Module.compHom (Coeff S ⊤) c
  let _ := scalars D c p (Parameter.image u M q)
  let _ := scalarTower D c p (Parameter.image u M q)
  dsimp only
  intro x y hy
  change (mathlibEquiv u M q c p l a b hf hM x).val n = _
  rw [mathlibEquiv,LinearEquiv.trans_apply,completionEquiv_apply]
  change compare u M q c p (mixed l n)
    (Tower.reduceEquiv (generated l)
      (fun k => multiples D c p (Parameter.image u M q) (mixed l k))
      (power_submodule D c p (Parameter.image u M q) l) n (x.val n)) = _
  rw [hy,Tower.reduceEquiv_mk,compare_mk]

theorem independent {m : List (Coeff S ⊤)} (hm : ideal m = I) (n : ℕ) :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p (Parameter.image u M q)
    let _ := scalarTower D c p (Parameter.image u M q)
    ∀ x : AdicCompletion I (E u q c p M),
      pushMap u q c p (presentation u M (same_power l D (hi.trans hm.symm) n)).hom
        ((presentedEquiv u M q c p l a b hf hM I hi x).val n) =
        (presentedEquiv u M q c p m a b hf hM I hm x).val n := by
  let _ := ring D
  let _ := Module.compHom (Coeff S ⊤) c
  let _ := scalars D c p (Parameter.image u M q)
  let _ := scalarTower D c p (Parameter.image u M q)
  dsimp only
  intro x
  obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [presentedEquiv_apply u M q c p l a b hf hM I hi n x y hy.symm,
    presentedEquiv_apply u M q c p m a b hf hM I hm n x y hy.symm]
  unfold toCut
  rw [← push_comp,out_presentation]
end Oka.Grauert.Adic
