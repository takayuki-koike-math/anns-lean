module

public import Oka.LocalFormalFunctions
public import Oka.LocalFibreExcision

/-! Formal functions on the original fibre for any local presentation supported at the point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalAdic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open Locality
variable {I : Ideal (stalk S p)} (P : Equations S p I)

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hp : P.closedAt D)


include a b hf hM hp

theorem fibre_formal_functions : Function.Bijective (onFibre u M q c p P a hp) :=
  (excisionEquiv u M q c p P a hp).bijective.comp (formal_functions u M q c p P a b hf hM)

def fibreEquiv : completion u M q c p I ≃ₗ[ℂ] compatible u M q c p P :=
  LinearEquiv.ofBijective _ (fibre_formal_functions u M q c p P a b hf hM hp)

theorem fibreEquiv_into (v : E u q c p M) (n : ℕ) :
    (fibreEquiv u M q c p P a b hf hM hp (toCompletion u M q c p I v)).val n =
      specialize u M q c p P a hp n v :=
  onFibre_into u M q c p P a hp v n

theorem fibre_detects (hi : I ≠ ⊤) (v w : E u q c p M) :
    v = w ↔ ∀ n, specialize u M q c p P a hp n v = specialize u M q c p P a hp n w := by
  refine ⟨by rintro rfl; exact fun _ => rfl,fun h => ?_⟩
  apply separated u M q c p a b hf hM hi
  apply (fibre_formal_functions u M q c p P a b hf hM hp).injective
  exact Subtype.ext (funext fun n => (onFibre_into u M q c p P a hp v n).trans
    ((h n).trans (onFibre_into u M q c p P a hp w n).symm))

def fibreIndependence (P' : Equations S p I) (hp' : P'.closedAt D) :
    compatible u M q c p P ≃ₗ[ℂ] compatible u M q c p P' :=
  (fibreEquiv u M q c p P a b hf hM hp).symm.trans (fibreEquiv u M q c p P' a b hf hM hp')

theorem fibre_independent (P' : Equations S p I) (hp' : P'.closedAt D) (v : completion u M q c p I) :
    fibreIndependence u M q c p P a b hf hM hp P' hp' (onFibre u M q c p P a hp v) =
      onFibre u M q c p P' a hp' v := by
  change fibreEquiv u M q c p P' a b hf hM hp' ((fibreEquiv u M q c p P a b hf hM hp).symm
    (fibreEquiv u M q c p P a b hf hM hp v)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end Oka.Grauert.LocalAdic
