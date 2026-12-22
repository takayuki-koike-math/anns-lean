module

public import ANNS.ChapterIII.RegularSliceExceptions

/-! # ANNS III.2.99. Almost every projection fiber is transverse inside the ambient manifold. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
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
open Metric
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (field carrier)
variable (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)
open scoped ENNReal NNReal
open MeasureTheory.Measure
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
  (Transverse base)
variable (q : R.space) (L : H n →L[ℂ] H p)

namespace Param

include ha in
theorem transverse_chart (y : s.domain.space) :
    ∀ᵐ v ∂(volume : Measure (Model p)),
      ∀ z ∈ (s.coordinates h a b id q y).sheet.domain, base L (s.view h a b y q z) = v →
        Transverse h a q L A (s.project ((coord b y).symm z)) := by
  let P := (s.coordinates h a b id q y).sheet
  have hi := Slicing.ignored volume (P.smooth L) (t := {z | jac L (P.frame z) ≠ 0})
    (fun z hz hn => (P.det L z hz).trans (not_ne_iff.mp hn))
  filter_upwards [hi] with v hv z hz he
  have hn : jac L (P.frame z) ≠ 0 := hv z hz he
  refine ⟨Atlas.Paired.join p z,s.viewC h a b y q,
    s.view_analytic h a b y q hz.1 hz.2,rfl,?_,?_⟩
  · have hu := s.continuous.continuousAt.comp ((b.coord y).continuousAt_symm hz.1.2)
    filter_upwards [hu.preimage_mem_nhds ((a.coord q).open_source.mem_nhds hz.2)] with w hw
    exact ⟨_,⟨s.mem_set ha _,hw⟩,rfl⟩
  intro h0
  apply hn
  change Complex.normSq (LinearMap.det (L.comp
    (fderiv ℂ (s.viewC h a b y q) (Atlas.Paired.join p z))).toLinearMap) = 0
  rw [h0,map_zero]

include b ha hp in
theorem transverse_ae (hb : AnalyticSubset R B) (hd : closure (A \ B) = A) :
    ∀ᵐ v ∂(volume : Measure (Model p)), ∀ x ∈ A ∩ (a.coord q).source,
      base L (a.coord q x) = v → x ∈ regularPart R A ∧ x ∉ B ∧ Transverse h a q L A x := by
  let := s.smooth.countable
  obtain ⟨I,hI,he⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y => (coord b y).source) (fun y => (coord b y).open_source)
  let := hI.to_subtype
  filter_upwards [regular_values_ae h a ha hp q L hb hd,ae_all_iff.mpr
    (fun y : I => s.transverse_chart h a b ha q L y.val)] with v hv ht x hx hv'
  obtain ⟨hr,hn⟩ := hv x hx hv'
  refine ⟨hr,hn,?_⟩
  have hi : Set.range s.project = regularPart R A := s.image
  obtain ⟨z,rfl⟩ := hi.ge hr
  have hz : z ∈ ⋃ y ∈ I,(coord b y).source :=
    he.ge (mem_iUnion.mpr ⟨z,Atlas.Paired.mem b _⟩)
  obtain ⟨y,hy,hs⟩ := mem_iUnion₂.mp hz
  have hh := (coord b y).left_inv hs
  have hc : coord b y z ∈ (s.coordinates h a b id q y).sheet.domain := by
    refine ⟨(coord b y).map_source hs,?_⟩
    change s.project ((coord b y).symm (coord b y z)) ∈ (a.coord q).source
    rw [hh]
    exact hx.2
  have ht' : base L (s.view h a b y q (coord b y z)) = v := by
    change base L (a.coord q (s.project ((coord b y).symm (coord b y z)))) = v
    rwa [hh]
  simpa only [hh] using ht ⟨y,hy⟩ _ hc ht'

end Param

include ha hp in
theorem transverse_ae (hb : AnalyticSubset R B) (hd : closure (A \ B) = A) :
    ∀ᵐ v ∂(volume : Measure (Model p)), ∀ x ∈ A ∩ (a.coord q).source,
      base L (a.coord q x) = v → x ∈ regularPart R A ∧ x ∉ B ∧ Transverse h a q L A x :=
  (regularParam (example_2_31_i h) ha).transverse_ae h a
    (regular_pure (example_2_31_i h) ha hp) ha hp q L hb hd

end ANNS.ChapterIII.RegularIntegration

