module

public import ANNS.ChapterIII.RegularDivisorFormula

/-! # ANNS III.2.98. Integration of an arbitrary Weil divisor; semipositivity in the effective case. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3180000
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

structure DivisorIntegral (D : Weil.Divisor R)
    (T : StrongDual ℂ (Test h a C K ((n-1)*2))) : Prop where
  formula : DivisorFormula h a C K D T
  closed : Closed h a C K ((n-1)*2) T
  support : supportedOn h a C K (Weil.support D) ((n-1)*2) T
  compact : IsCompact (Weil.support D) → compactSupport h a C K ((n-1)*2) T
  bidegree : 0 < n → PureCurrent h a C K 1 1 ((n-1)*2) T
  measures : MeasureCoefficients h a C K (⋃ P,⋃ (_ : D.val P ≠ 0),regularPart R P.val)
    ((n-1)*2) T
  positive : Weil.Effective D → PositiveCurrent h a C K (n-1) T
  weak : Weil.Effective D → ∀ f : Test h a C K ((n-1)*2), Weak h a C (n-1) f.val → 0 ≤ T f

theorem divisor_integral : DivisorIntegral h a C K D (divisor h a C K D) := by
  let F := primeFamily h a C K
  refine ⟨divisor_formula h a C K D,
    F.total_closed D (fun P => (prime_integral h a C K P).closed),
    F.support_total D,F.compact_total D,?_,
    F.total_measures D (U := fun P => regularPart R P.val)
      (fun P => (prime_integral h a C K P).measures),
    fun hd => Family.positive D F hd (fun P => (prime_integral h a C K P).positive),
    fun hd f he => F.nonnegative D hd f (fun P => (prime_integral h a C K P).weak f he)⟩
  intro hn
  apply F.total_type D (by omega)
  intro P
  simpa only [show n - (n - 1) = 1 by omega] using (prime_integral h a C K P).bidegree

theorem remark_2_98 :
    ∃! T, DivisorIntegral h a C K D T :=
  ⟨_,divisor_integral h a C K D,fun _ ht => (divisor_formula_iff h a C K D _).mp ht.formula⟩

variable {h a C K} {D : Weil.Divisor R} {T U : StrongDual ℂ (Test h a C K ((n-1)*2))}

theorem DivisorIntegral.eq (ht : DivisorIntegral h a C K D T) :
    T = divisor h a C K D :=
  (divisor_formula_iff h a C K D _).mp ht.formula

theorem DivisorIntegral.unique (ht : DivisorIntegral h a C K D T)
    (hu : DivisorIntegral h a C K D U) : T = U :=
  ht.eq.trans hu.eq.symm

end ANNS.ChapterIII.RegularIntegration
