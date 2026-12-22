module

public import ANNS.ChapterIII.RegularSliceSheet
public import ANNS.ChapterIII.ProjectionDensity

/-! # ANNS III.2.99. Horizontal projection on the regular part with compactly supported coordinate weights. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3730000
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
open ANNS.ChapterIII.Slicing (row SumIntegral reindex)
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
  (Horizontal horizontal horizontal_eval base)
namespace Param

variable (P : Division (coord b)) (q : R.space) (L : H n →L[ℂ] H p) (ψ : H n → ℂ)
    {f : Test h a C K (p*2)} (hf : Horizontal h a C K q L ψ f) (i : P.Index)

def loadAt (x : s.domain.space) : ℂ :=
  P.weight i x • ψ (s.inChart h a q x)

def pullAt (f : Test h a C K (p*2)) : Model p → ℂ :=
  weighted (s.charts b P.point) P.weight (s.densities h a b C P.point f.val) i

theorem pullAt_integrable (f : Test h a C K (p*2)) :
    IntegrableOn (s.pullAt h a b C K P i f) (s.charts b P.point i).target volume :=
  P.weights.weighted_integrable
    (b := s.densities h a b C P.point f.val)
    (fun i => s.density_integrable h a b C f.val (P.point i)) i

theorem loadAt_supported (x : s.domain.space) (hx : x ∈ s.window h a q)
    (hn : s.loadAt h a b P q ψ i x ≠ 0) :
    x ∈ (s.coordinates h a b P.point q i).sheet.param ''
      (s.coordinates h a b P.point q i).sheet.domain := by
  have hs : x ∈ (coord b (P.point i)).source := P.weights.inside i
    (subset_tsupport _ (show P.weight i x ≠ 0 from fun he => hn (by rw [loadAt,he,zero_smul])))
  have he := (coord b (P.point i)).left_inv hs
  refine ⟨_,⟨(coord b (P.point i)).map_source hs,?_⟩,he⟩
  change (coord b (P.point i)).symm (coord b (P.point i) x) ∈ s.window h a q
  rwa [he]

include hf in
theorem pullAt_eq (z : Model p) (hz : z ∈ (s.coordinates h a b P.point q i).sheet.domain) :
    s.pullAt h a b C K P i f z =
      jac L ((s.coordinates h a b P.point q i).sheet.frame z) •
        s.loadAt h a b P q ψ i ((s.coordinates h a b P.point q i).sheet.param z) := by
  rw [pullAt,weighted,s.eval h a b C P.point q f.val i hz.1 hz.2,
    hf.on_chart (s.inChart h a q ((s.charts b P.point i).symm z)) ((a.coord q).map_source hz.2),ContinuousAlternatingMap.smul_apply,
    horizontal_eval,loadAt,smul_comm (jac L _)]
  congr 1
  rw [Complex.real_smul,smul_eq_mul,mul_comm]
  rfl

include hf in
theorem pullAt_off (z : Model p) (hz : z ∈ (s.charts b P.point i).target \
    (s.coordinates h a b P.point q i).sheet.domain) :
    s.pullAt h a b C K P i f z = 0 := by
  have hd : s.densities h a b C P.point f.val i z = 0 :=
    s.density_zero h a b C f.val (P.point i) z (hf.off _ fun he => hz.2 ⟨hz.1,he⟩)
  rw [pullAt,weighted,hd,smul_zero]

end Param

end ANNS.ChapterIII.RegularIntegration

