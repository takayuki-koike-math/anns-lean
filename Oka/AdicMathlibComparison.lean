module

public import Oka.AdicCompletionModel
public import Oka.AdicClosedFibre

/-! The completed higher direct-image stalk in the mathlib model, for general zero sets and for a closed fibre. -/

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


/-- Formal functions, with mathlib's adic completion on the left. -/
def mathlibEquiv :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p (Parameter.image u M q)
    let _ := scalarTower D c p (Parameter.image u M q)
    AdicCompletion (ideal l) (E u q c p M) ≃ₗ[ℂ] formalImages u M q c p l :=
  let _ := ring D
  let _ := Module.compHom (Coeff S ⊤) c
  let _ := scalars D c p (Parameter.image u M q)
  let _ := scalarTower D c p (Parameter.image u M q)
  (model D c p _ l).trans (completionEquiv u M q c p l a b hf hM)

theorem mathlibEquiv_of (x : E u q c p M) (n : ℕ) :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p (Parameter.image u M q)
    let _ := scalarTower D c p (Parameter.image u M q)
    (mathlibEquiv u M q c p l a b hf hM (AdicCompletion.of (ideal l) (E u q c p M) x)).val n =
      toCut u q c p M (mixed l n) x := by
  let _ := ring D
  let _ := Module.compHom (Coeff S ⊤) c
  let _ := scalars D c p (Parameter.image u M q)
  let _ := scalarTower D c p (Parameter.image u M q)
  dsimp only
  rw [mathlibEquiv,LinearEquiv.trans_apply,completionEquiv_apply,model_of,compare_mk]

variable (hp : Only D l p)

def mathlibFibreEquiv :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p (Parameter.image u M q)
    let _ := scalarTower D c p (Parameter.image u M q)
    AdicCompletion (ideal l) (E u q c p M) ≃ₗ[ℂ] sections u M q c p l :=
  let _ := ring D
  let _ := Module.compHom (Coeff S ⊤) c
  let _ := scalars D c p (Parameter.image u M q)
  let _ := scalarTower D c p (Parameter.image u M q)
  (model D c p _ l).trans (closedEquiv u M q c p l a hp b hf hM)

theorem mathlibFibreEquiv_of (x : E u q c p M) (n : ℕ) :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p (Parameter.image u M q)
    let _ := scalarTower D c p (Parameter.image u M q)
    (mathlibFibreEquiv u M q c p l a b hf hM hp
      (AdicCompletion.of (ideal l) (E u q c p M) x)).val n =
      fibreEquiv u M q c p l a hp n (toCut u q c p M (mixed l n) x) := by
  let _ := ring D
  let _ := Module.compHom (Coeff S ⊤) c
  let _ := scalars D c p (Parameter.image u M q)
  let _ := scalarTower D c p (Parameter.image u M q)
  dsimp only
  rw [mathlibFibreEquiv,LinearEquiv.trans_apply,closedEquiv_apply,model_of,change_mk]

end Oka.Grauert.Adic
