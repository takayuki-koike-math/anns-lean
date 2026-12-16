module

public import Oka.AdicFibreSystem
public import Oka.TowerComparison

/-! The formal comparison to ordinary cohomology of all infinitesimal neighbourhoods on the fixed closed fibre. -/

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
open OnFibre
variable [T2Space X] [T1Space Y]
variable (a : Atlas A) (hp : Only D l p)


abbrev sections := ↥(Tower.limit (restrictions u M q c p l))

def change (n : ℕ) :
    residue D c p (Parameter.image u M q) (mixed l n) →ₗ[ℂ] ↥(onLevel u M q c p l n) :=
  (fibreEquiv u M q c p l a hp n).toLinearMap.comp (compare u M q c p (mixed l n))

theorem change_mk (n : ℕ) (x : E u q c p M) :
    change u M q c p l a hp n (Submodule.Quotient.mk x) =
      fibreEquiv u M q c p l a hp n (toCut u q c p M (mixed l n) x) := rfl

def levelEquiv : formalImages u M q c p l ≃ₗ[ℂ] sections u M q c p l :=
  Tower.liftEquiv (fibreEquiv u M q c p l a hp) (commutes u M q c p l a hp)

def onFibre :
    completed D c p (Parameter.image u M q) l →ₗ[ℂ] sections u M q c p l :=
  (levelEquiv u M q c p l a hp).toLinearMap.comp (formal u M q c p l)

theorem onFibre_apply (x : completed D c p (Parameter.image u M q) l) (n : ℕ) :
    (onFibre u M q c p l a hp x).val n = change u M q c p l a hp n (x.val n) := rfl

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)

include a hp b hf hM in
theorem fibre_formal_functions : Function.Bijective (onFibre u M q c p l a hp) :=
  (levelEquiv u M q c p l a hp).bijective.comp (formal_functions u M q c p l a b hf hM)

def closedEquiv :
    completed D c p (Parameter.image u M q) l ≃ₗ[ℂ] sections u M q c p l :=
  LinearEquiv.ofBijective _ (fibre_formal_functions u M q c p l a hp b hf hM)

theorem closedEquiv_apply (x : completed D c p (Parameter.image u M q) l) (n : ℕ) :
    (closedEquiv u M q c p l a hp b hf hM x).val n =
      change u M q c p l a hp n (x.val n) := rfl

end Oka.Grauert.Adic
