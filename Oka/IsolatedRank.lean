module

public import Oka.IsolatedIndependence

/-! Finite-dimensionality of intrinsic infinitesimal-fibre cohomology for coherent coefficients with proper support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Isolated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars) {J : Ideal (stalk S p)}

include a b hf hM hc
theorem finite (t : AtPoint D p J) (n : ℕ) :
    FiniteDimensional ℂ (H u q c p d M J n) := by
  let W := primary D b p J t
  let hw := primary_closed D b p J t
  let _ := LocalAdic.finite_level u M q c p W a b hf hM hw hc n
  exact Module.Finite.equiv (level u q c p d a b hf W hw n)

theorem finite_closed : FiniteDimensional ℂ (TraceBase.H u q c p d M) := by
  let _ := FlatFamily.finite u M c a b hf hM hc q p
  exact Module.Finite.equiv (TraceBase.closed u q c p d a b hf)
end Oka.Grauert.Isolated
