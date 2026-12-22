module

public import ANNS.ChapterIII.RegularCurrentMajorant
public import ANNS.ChapterIII.RegularIntegralComparison
public import ANNS.ChapterIII.WeilIntegration

/-! # ANNS III.2.98. The family of integration currents for all prime divisors. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2880000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k p q : ℕ}
    {A B : Set R.space} {D : Opens (H n)}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)
open Bidegree Bidegree.Frame Metric
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (field carrier)
variable {ι : Type} (t : ι → s.domain.space) {u : ι → s.domain.space → ℝ}
open scoped ComplexOrder BoundedContinuousFunction
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
  (atPoint HasType PureCurrent PositiveCurrent Weak Strong supportedOn compactSupport
    SmoothScalar mulTest MeasureCoefficients Closed)
variable (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)
open DivisorCurrent
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (supp)
variable (P : Weil.Component R) (D : Weil.Divisor R)

def primeFamily : Family h a C K ((n-1)*2) where
  term P := integral h a C K P.property.1 (prime_dimension h a P).2
  support P := (regular_integral h a C K P.property.1 (prime_dimension h a P).2
    (Nat.sub_le n 1)).support

theorem prime_integral :
    IsRegularIntegral h a C K P.val (n-1) ((primeFamily h a C K).term P) :=
  regular_integral h a C K P.property.1 (prime_dimension h a P).2 (Nat.sub_le n 1)

theorem prime_majorant (f : Test h a C K ((n-1)*2)) :
    ∃ g : Test h a C K ((n-1)*2), Strong h a C (n-1) g.val ∧
      ∀ P, ‖(primeFamily h a C K).term P f‖ ≤ ((primeFamily h a C K).term P g).re := by
  obtain ⟨g,hg,he⟩ := uniform_majorant h a C K f
  exact ⟨g,hg,fun P => he _ _ (prime_integral h a C K P)⟩

theorem prime_iff {T : StrongDual ℂ (Test h a C K ((n-1)*2))} :
    IsRegularIntegral h a C K P.val (n-1) T ↔ T = (primeFamily h a C K).term P :=
  ⟨fun ht => ht.unique (prime_integral h a C K P),
    fun he => he.symm ▸ prime_integral h a C K P⟩

theorem prime_eq {T : StrongDual ℂ (Test h a C K ((n-1)*2))}
    (ht : IsIntegral h a C K P.val (n-1) T) :
    T = (primeFamily h a C K).term P :=
  (prime_iff h a C K P).mp (of_source_integral P.property.1 (prime_dimension h a P).2 ht)

theorem family_unique {F : Family h a C K ((n-1)*2)} (hf : Terms h a C K F) :
    F = primeFamily h a C K := by
  have he : F.term = (primeFamily h a C K).term :=
    funext fun P => prime_eq h a C K P (hf P)
  suffices ∀ F G : Family h a C K ((n-1)*2), F.term = G.term → F = G from this _ _ he
  rintro ⟨f,hf⟩ ⟨g,hg⟩ e
  change f = g at e
  subst g
  rfl

end ANNS.ChapterIII.RegularIntegration

