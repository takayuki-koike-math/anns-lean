module

public import Oka.TopFibreGrowth

/-! Analytic jump loci on analytic subsets carrying a top-degree bound, and constancy of actual closed fibre dimension on reduced bases. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TopFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank CohomologicalDimension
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
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable (ht : Adic.AtMost u q p (moduleSupport M))
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (hD : ∀ V, Function.Injective (D.map V))
variable (bound : ∀ y : Y, CohomologicalDimension.relative M y a hf ≤ q)

include a b hf hM hc

theorem jump_on (e : AnalyticSubset B E) (t : ∀ y ∈ E, relative M y a hf ≤ q) (m : ℕ) :
    AnalyticSubset B (E ∩ {y | m ≤ ClosedFibre.h u M c d q y}) := by
  obtain ⟨Z,hZ,k⟩ := threshold u M q c a b hf hM hc m
  rw [closed_eq u q c d a b hf]
  have j : E ∩ {y | m ≤ first u M q c b y} = E ∩ Z := by
    ext y
    exact and_congr_right fun hy => (k y (t y hy)).symm
  rw [j]
  exact AnalyticSets.inter e hZ

theorem upper_closed (e : relative M p a hf ≤ q) :
    ∀ᶠ y in 𝓝 p, relative M y a hf ≤ q → ClosedFibre.h u M c d q y ≤ ClosedFibre.h u M c d q p := by
  rw [closed_eq u q c d a b hf]
  exact upper u M q c p a b hf hM hc e

include hD in
theorem closed_constant (e : ∀ᶠ y in 𝓝 p, relative M y a hf ≤ q) (r : ℕ) :
    (∀ᶠ y in 𝓝 p, ClosedFibre.h u M c d q y = r) ↔ FreeNear (Parameter.image u M q) p r := by
  rw [closed_eq u q c d a b hf]
  exact TopFibre.constant_iff u M q c p a b hf hM hc hD e r

include bound

theorem closed_analytic (m : ℕ) : AnalyticSubset B {y | m ≤ ClosedFibre.h u M c d q y} := by
  rw [closed_eq u q c d a b hf]
  exact jumps u M q c a b hf hM hc bound m

theorem closed_semicontinuity : UpperSemicontinuous (ClosedFibre.h u M c d q) := by
  rw [closed_eq u q c d a b hf]
  exact semicontinuity u M q c a b hf hM hc bound
end Oka.Grauert.TopFibre
