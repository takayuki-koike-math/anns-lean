module

public import Oka.AdicFiniteIdeal
public import Oka.AdicMathlibComparison

/-! Formal functions for finitely generated ideals, with arbitrary finite presentations. -/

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


include hi in
def presentedEquiv :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p (Parameter.image u M q)
    let _ := scalarTower D c p (Parameter.image u M q)
    AdicCompletion I (E u q c p M) ≃ₗ[ℂ] formalImages u M q c p l := by
  subst I
  exact mathlibEquiv u M q c p l a b hf hM

theorem presentedEquiv_of (x : E u q c p M) (n : ℕ) :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p (Parameter.image u M q)
    let _ := scalarTower D c p (Parameter.image u M q)
    (presentedEquiv u M q c p l a b hf hM I hi (AdicCompletion.of I (E u q c p M) x)).val n =
      toCut u q c p M (mixed l n) x := by
  subst I
  exact mathlibEquiv_of u M q c p l a b hf hM x n

variable (hI : I.FG)

def idealEquiv :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p (Parameter.image u M q)
    let _ := scalarTower D c p (Parameter.image u M q)
    AdicCompletion I (E u q c p M) ≃ₗ[ℂ] formalImages u M q c p (generators hI) :=
  presentedEquiv u M q c p _ a b hf hM I (ideal_generators hI)

theorem idealEquiv_of (x : E u q c p M) (n : ℕ) :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p (Parameter.image u M q)
    let _ := scalarTower D c p (Parameter.image u M q)
    (idealEquiv u M q c p a b hf hM I hI (AdicCompletion.of I (E u q c p M) x)).val n =
      toCut u q c p M (mixed (generators hI) n) x :=
  presentedEquiv_of u M q c p _ a b hf hM I (ideal_generators hI) x n

variable (hp : Isolated D I p)

def idealFibreEquiv :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p (Parameter.image u M q)
    let _ := scalarTower D c p (Parameter.image u M q)
    AdicCompletion I (E u q c p M) ≃ₗ[ℂ] sections u M q c p (generators hI) :=
  let _ := ring D
  let _ := Module.compHom (Coeff S ⊤) c
  let _ := scalars D c p (Parameter.image u M q)
  let _ := scalarTower D c p (Parameter.image u M q)
  (idealEquiv u M q c p a b hf hM I hI).trans
    (levelEquiv u M q c p _ a ((isolated_iff hI D p).mp hp))

theorem idealFibreEquiv_of (x : E u q c p M) (n : ℕ) :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p (Parameter.image u M q)
    let _ := scalarTower D c p (Parameter.image u M q)
    (idealFibreEquiv u M q c p a b hf hM I hI hp (AdicCompletion.of I (E u q c p M) x)).val n =
      fibreEquiv u M q c p _ a ((isolated_iff hI D p).mp hp) n
        (toCut u q c p M (mixed (generators hI) n) x) := by
  let _ := ring D
  let _ := Module.compHom (Coeff S ⊤) c
  let _ := scalars D c p (Parameter.image u M q)
  let _ := scalarTower D c p (Parameter.image u M q)
  dsimp only
  change fibreEquiv u M q c p _ a ((isolated_iff hI D p).mp hp) n
    ((idealEquiv u M q c p a b hf hM I hI (AdicCompletion.of I (E u q c p M) x)).val n) = _
  rw [idealEquiv_of]
end Oka.Grauert.Adic
