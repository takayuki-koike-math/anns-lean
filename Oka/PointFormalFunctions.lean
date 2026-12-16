module

public import Oka.LocalFibreFunctions

/-! Formal functions at every point of the analytic base, in terms of mathlib's completion at the actual maximal ideal. -/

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

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)


abbrev pointSystem := compatible u M q c p (coordinates D b p)

def comparison : completion u M q c p (maximal D p) →ₗ[ℂ] pointSystem u M q c p b :=
  onFibre u M q c p (coordinates D b p) a (coordinates_closed D b p)

def toLevel (n : ℕ) :=
  specialize u M q c p (coordinates D b p) a (coordinates_closed D b p) n

include a b hf hM

theorem point_formal_functions : Function.Bijective (comparison u M q c p a b) :=
  fibre_formal_functions u M q c p _ a b hf hM (coordinates_closed D b p)

/-- No equations or global generators are required as input. -/
def pointEquiv :
    let _ := StalkRing.ring D p
    let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
    let _ := structureAt c (Parameter.image u M q) p
    let _ := tower c (Parameter.image u M q) p
    AdicCompletion (maximal D p) (E u q c p M) ≃ₗ[ℂ] pointSystem u M q c p b :=
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := structureAt c (Parameter.image u M q) p
  let _ := tower c (Parameter.image u M q) p
  fibreEquiv u M q c p _ a b hf hM (coordinates_closed D b p)

theorem pointEquiv_of (v : E u q c p M) (n : ℕ) :
    let _ := StalkRing.ring D p
    let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
    let _ := structureAt c (Parameter.image u M q) p
    let _ := tower c (Parameter.image u M q) p
    (pointEquiv u M q c p a b hf hM
      (AdicCompletion.of (maximal D p) (E u q c p M) v)).val n = toLevel u M q c p a b n v :=
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := structureAt c (Parameter.image u M q) p
  let _ := tower c (Parameter.image u M q) p
  fibreEquiv_into u M q c p _ a b hf hM (coordinates_closed D b p) v n

theorem germ_ext (v w : E u q c p M) :
    v = w ↔ ∀ n, toLevel u M q c p a b n v = toLevel u M q c p a b n w :=
  fibre_detects u M q c p _ a b hf hM (coordinates_closed D b p)
    (maximal_ne_top p D b) v w

end Oka.Grauert.LocalAdic
