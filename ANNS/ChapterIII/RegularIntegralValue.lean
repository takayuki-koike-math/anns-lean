module

public import ANNS.ChapterIII.RegularAbsoluteConvergence
public import ANNS.ChapterIII.RegularPartitionChange

/-! # ANNS III.2.96. The value of the regular integral is independent of the subordinate partition. -/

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

theorem division_exists : Nonempty (Division (coord b)) := by
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := ChartedSpace.locallyCompactSpace (Model p) s.domain.space
  exact Division.of_cover (oriented b).covers

def division := Classical.choice (s.division_exists b)

/-- The integral of a test form on the regular part. -/
def value (f : Test h a C K (p*2)) : ℂ :=
  s.sum h a b C (s.division b).point (s.division b).weight f.val

variable (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)
    (f : Test h a C K (p*2)) (P Q : Division (coord b))

include ha hp in
theorem sum_independent :
    s.sum h a b C P.point P.weight f.val = s.sum h a b C Q.point Q.weight f.val := by
  let := charted b
  have hs : Summable (Function.uncurry (P.mixed Q (s.density h a b C f.val))) :=
    s.summable_term h a b C K (fun k : P.Index × Q.Index => P.point k.1)
      ha hp (P.pair_weights Q) f
  exact P.independent Q (s.density h a b C f.val) (oriented b)
    (s.density_compatible h a b C f.val) (s.density_integrable h a b C f.val) hs

include ha hp in
theorem value_sum : s.value h a b C K f = s.sum h a b C P.point P.weight f.val :=
  s.sum_independent h a b C K ha hp f (s.division b) P

include ha hp in
theorem formula :
    Summable (s.absolute h a b C P.point P.weight f.val) ∧
    HasSum (s.term h a b C P.point P.weight f.val) (s.value h a b C K f) := by
  rw [s.value_sum h a b C K ha hp f P]
  exact ⟨s.absolute_convergence h a b C K P.point ha hp P.weights f,
    s.hasSum h a b C K P.point ha hp P.weights f⟩

end Param

end ANNS.ChapterIII.RegularIntegration
