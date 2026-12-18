module

public import Oka.TraceChangeCriterion

/-! Specialization is the map on inverse-image cohomology induced by quotienting the coefficients on X. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase ProperBase IdealFamily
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
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}

abbrev specialize (M : SheafOfModules.{0} R) :=
  rightMap f p (toClosed u d {p} M) q

abbrev Good (M : SheafOfModules.{0} R) : Prop :=
  Function.Surjective (specialize u q p d M)

include a b hf hM hr
variable (k : FlatAlong u M p d)
include k

theorem good_iff :
    Good u q p d M ↔ Function.Surjective (FlatFamily.beta u M c a b q p) := by
  have t := b.analytic_finite (Set.finite_singleton p)
  exact iff_maximal u q c p d a b hf hM hr k (closed_coherent u d b t hM)
    (IdealFamily.analytic D b t) (closed_presentation u d b t hM.1) (along_point p D)

include c in
theorem reduction_iff :
    Reduces u.σ p q (maximal D p) (toClosed u d {p} M) ↔ Good u q p d M := by
  have t := b.analytic_finite (Set.finite_singleton p)
  exact iff_reduces u q c p d a b hf hM hr k (closed_coherent u d b t hM)
    (IdealFamily.analytic D b t) (closed_presentation u d b t hM.1) (along_point p D)

include c in
theorem free_iff (t : Good u q p d M) :
    (∃ n, LocalRank.FreeNear (Parameter.image u M q) p n) ↔
      ∀ i, q = i+1 → Good u i p d M := by
  simp only [good_iff u _ c p d a b hf hM hr k]
  exact FlatFamily.locally_free_iff u c d a b hf hM hr p k q
    ((good_iff u q c p d a b hf hM hr k).mp t)
end Oka.Grauert.TraceChange
