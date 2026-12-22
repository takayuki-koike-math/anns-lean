module

public import ANNS.ChapterIII.RegularPrimeFamily

/-! # ANNS III.2.98. The locally finite divisor integral characterized on every compact carrier. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2920000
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

/-- One additive map on the entire group of Weil divisors. -/
def divisor : Weil.Divisor R →+ StrongDual ℂ (Test h a C K ((n-1)*2)) :=
  (primeFamily h a C K).hom

/-- On every compact set one uses exactly the finitely many components
meeting that set with nonzero coefficient. -/
def DivisorFormula (D : Weil.Divisor R) (T : StrongDual ℂ (Test h a C K ((n-1)*2))) : Prop :=
  ∀ (f : Test h a C K ((n-1)*2)) (A : Set R.space) (hc : IsCompact A),
    supp h a C f.val ⊆ A →
    T f = ∑ P ∈ (Weil.on_compact D hc).toFinset, (D.val P : ℂ) *
      integral h a C K P.property.1 (prime_dimension h a P).2 f

theorem divisor_formula : DivisorFormula h a C K D (divisor h a C K D) :=
  fun f _ hc hs => (primeFamily h a C K).finite_sum D f hc hs

theorem divisor_formula_iff (T : StrongDual ℂ (Test h a C K ((n-1)*2))) :
    DivisorFormula h a C K D T ↔ T = divisor h a C K D := by
  refine ⟨fun ht => ?_,fun he => he.symm ▸ divisor_formula h a C K D⟩
  apply ContinuousLinearMap.ext
  intro f
  have hk := (carrier h a C K f).isCompact
  exact (ht f _ hk Subset.rfl).trans (divisor_formula h a C K D f _ hk Subset.rfl).symm

theorem remark_2_98_hom :
    ∃! J : Weil.Divisor R →+ StrongDual ℂ (Test h a C K ((n-1)*2)),
      ∀ D, DivisorFormula h a C K D (J D) := by
  exact ⟨divisor h a C K,divisor_formula h a C K,fun J hj =>
    AddMonoidHom.ext fun D => (divisor_formula_iff h a C K D _).mp (hj D)⟩

theorem divisor_single :
    divisor h a C K (Principal.single P) = (primeFamily h a C K).term P :=
  (primeFamily h a C K).single P

theorem divisor_eq {T : StrongDual ℂ (Test h a C K ((n-1)*2))}
    (ht : IsDivisorIntegral h a C K D T) :
    T = divisor h a C K D := by
  obtain ⟨F,hF,rfl⟩ := ht
  apply ContinuousLinearMap.ext
  intro f
  change F.total D f = (primeFamily h a C K).total D f
  rw [F.total_apply,Family.total_apply]
  apply tsum_congr
  intro P
  by_cases he : D.val P = 0
  · simp [he]
  rw [prime_eq h a C K P (hF.integral P he)]

end ANNS.ChapterIII.RegularIntegration
