module

public import ANNS.ChapterIII.RegularIntegralTheorem

/-! # ANNS III.2.96 and (204). Agreement across coordinate covers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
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
variable {C' : Centers h a} {K' : CompactExhaustion R.space}
    (f : Test h a C K (p*2)) (g : Test h a C' K' (p*2))

/-- Local agreement at points of the regular locus suffices, even if the
two tests use different coordinate covers and compact exhaustions. -/
def Agree : Prop :=
  ∀ x ∈ regularPart R A, localForm h a C f.val x (a.coord x x) =
    localForm h a C' g.val x (a.coord x x)

theorem Param.agree_density (he : Agree (A := A) h a C K f g)
    (y : s.domain.space) {z : Model p} (hz : z ∈ (coord b y).target) :
    s.density h a b C f.val y z = s.density h a b C' g.val y z := by
  let x := s.project ((coord b y).symm z)
  have hx : s.project ((coord b y).symm z) ∈ (a.coord x).source := a.mem x
  rw [s.density_chart h a b C y x f.val hz hx,s.density_chart h a b C' y x g.val hz hx]
  exact congrArg (fun t => t (fun i => fderiv ℝ (s.view h a b y x) z (basis p i)))
    (he x (s.mem _))

theorem Param.agree_current (he : Agree (A := A) h a C K f g) :
    s.current h a b C K ha hp f = s.current h a b C' K' ha hp g := by
  let P := s.division b
  rw [s.current_sum h a b C K ha hp P f,s.current_sum h a b C' K' ha hp P g]
  apply tsum_congr
  intro i
  unfold chartIntegral
  apply setIntegral_congr_fun (coord b (P.point i)).open_target.measurableSet
  intro z hz
  exact congrArg (fun w : ℂ => P.weight i ((coord b (P.point i)).symm z) • w)
    (s.agree_density h a b C K f g he _ hz)

variable {h a C K f g}

theorem IsRegularIntegral.agree {T : StrongDual ℂ (Test h a C K (p*2))}
    {U : StrongDual ℂ (Test h a C' K' (p*2))}
    (ht : IsRegularIntegral h a C K A p T) (hu : IsRegularIntegral h a C' K' A p U)
    (he : Agree (A := A) h a C K f g) :
    T f = U g := by
  obtain ⟨ha,hp,_⟩ := ht.formula
  rw [ht.eq_integral ha hp,hu.eq_integral ha hp]
  exact (regularParam (example_2_31_i h) ha).agree_current h a
    (regular_pure (example_2_31_i h) ha hp) C K ha hp f g he

end ANNS.ChapterIII.RegularIntegration

