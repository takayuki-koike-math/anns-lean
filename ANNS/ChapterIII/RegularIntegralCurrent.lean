module

public import ANNS.ChapterIII.RegularIntegralValue
public import ANNS.ChapterIII.WeakLimitCurrent

/-! # ANNS III.2.96. Continuity for the Chapter I topology on compactly supported tests. -/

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

namespace Param

variable (P : Division (coord b))

/-- A single weighted chart gives a continuous functional by Chapter I. -/
def contribution (i : P.Index) : StrongDual ℂ (Test h a C K (p*2)) := by
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  letI := charted b
  exact (ManifoldPullback.chartCurrent C s.project (s.project_smooth h a b) (basis p)
    (coord b (P.point i)) ((oriented b).smooth _) (P.weight i) (P.weights.continuous i)
    (P.weights.compact i) (P.weights.inside i) volume).comp
      ((C.formCover (Fin (p*2))).forget K)

theorem contribution_apply (i : P.Index) (f : Test h a C K (p*2)) :
    s.contribution h a b C K P i f = s.term h a b C P.point P.weight f.val i := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := charted b
  exact ManifoldPullback.chartCurrent_apply C s.project (s.project_smooth h a b)
    (basis p) (coord b (P.point i)) ((oriented b).smooth _) (P.weight i)
    (P.weights.continuous i) (P.weights.compact i) (P.weights.inside i) volume f.val

variable (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)

include ha hp in
theorem weak_convergence (f : Test h a C K (p*2)) :
    Tendsto (fun I : Finset P.Index => (∑ i ∈ I, s.contribution h a b C K P i) f)
      atTop (𝓝 (s.value h a b C K f)) := by
  have hv := (s.formula h a b C K ha hp f P).2
  simp only [sum_apply, s.contribution_apply h a b C K P]
  exact hv

include ha hp in
theorem continuous_integral :
    ∃ T : StrongDual ℂ (Test h a C K (p*2)), ∀ f, T f = s.value h a b C K f := by
  let P := s.division b
  exact Source.weak_limit h a C K (l := atTop)
    (fun I : Finset P.Index => ∑ i ∈ I, s.contribution h a b C K P i)
    (s.value h a b C K) (s.weak_convergence h a b C K P ha hp)

def current (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p) :
    StrongDual ℂ (Test h a C K (p*2)) := (s.continuous_integral h a b C K ha hp).choose

theorem current_apply (f : Test h a C K (p*2)) :
    s.current h a b C K ha hp f = s.value h a b C K f :=
  (s.continuous_integral h a b C K ha hp).choose_spec f

theorem computes (f : Test h a C K (p*2)) :
    Summable (s.absolute h a b C P.point P.weight f.val) ∧
      HasSum (s.term h a b C P.point P.weight f.val) (s.current h a b C K ha hp f) := by
  rw [s.current_apply h a b C K ha hp]
  exact s.formula h a b C K ha hp f P

end Param

end ANNS.ChapterIII.RegularIntegration

