module

public import ANNS.ChapterIII.SeriesVolume
public import ANNS.ChapterIII.InducedBox
public import ANNS.ChapterIII.RegularPullback

/-! # ANNS III.2.100. Compact pieces of the regular locus. Compact support is needed only on each chart. -/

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
variable {R T : LocRingSpC} {x : R.space}  {n m k p : ℕ}
    {A B : Set R.space}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open ComplexGeometry.AnalyticGeometry.Integration.Source
open ComplexGeometry.AnalyticGeometry.Integration.Restriction
open scoped TensorProduct
variable {Ω U V D : Opens (H n)} (q : R.space)
    (W : Window h a q Ω U) (y : s.domain.space) (w : s.domain.space → ℝ)

namespace Param

def overWindow : Set s.domain.space :=
  s.project ⁻¹' ((a.coord q).symm '' W.base)

theorem over_closed : IsClosed (s.overWindow h a q W) := by
  let := h.hausdorff
  exact (W.compact.image_of_continuousOn ((a.coord q).continuousOn_symm.mono W.chart)).isClosed.preimage
    s.continuous

theorem over_source {t : s.domain.space} (ht : t ∈ s.overWindow h a q W) :
    s.project t ∈ (a.coord q).source ∧ a.coord q (s.project t) ∈ W.base := by
  change s.project t ∈ (a.coord q).symm '' W.base at ht
  obtain ⟨z,hz,he⟩ := ht
  rw [← he,(a.coord q).right_inv (W.chart hz)]
  exact ⟨(a.coord q).map_target (W.chart hz),hz⟩

def patch : Set (Model p) :=
  {z | z ∈ (coord b y).target ∧ s.project ((coord b y).symm z) ∈ (a.coord q).source}

def boxOver : Set (Model p) :=
  coord b y '' (s.overWindow h a q W ∩ tsupport w)

theorem box_compact (hw : tsupport w ⊆ (coord b y).source) (ht : HasCompactSupport w) :
    IsCompact (s.boxOver h a b q W y w) :=
  ((show IsCompact (tsupport w) from ht).inter_left (s.over_closed h a q W)).image_of_continuousOn
    ((coord b y).continuousOn.mono (inter_subset_right.trans hw))

theorem box_patch (hw : tsupport w ⊆ (coord b y).source) :
    s.boxOver h a b q W y w ⊆ s.patch h a b q y := by
  rintro _ ⟨x,⟨ht,hs⟩,rfl⟩
  refine ⟨(coord b y).map_source (hw hs),?_⟩
  rw [(coord b y).left_inv (hw hs)]
  exact (s.over_source h a q W ht).1

theorem box_maps (hw : tsupport w ⊆ (coord b y).source) :
    MapsTo (s.view h a b y q) (s.boxOver h a b q W y w) W.base := by
  rintro _ ⟨x,⟨ht,hs⟩,rfl⟩
  change a.coord q (s.project ((coord b y).symm (coord b y x))) ∈ W.base
  rw [(coord b y).left_inv (hw hs)]
  exact (s.over_source h a q W ht).2

def plane (z : Model p) : H p →L[ℂ] H n :=
  fderiv ℂ (s.viewC h a b y q) (Atlas.Paired.join p z)

theorem plane_continuous : ContinuousOn (s.plane h a b q y) (s.patch h a b q y) := by
  intro z hz
  have hc := (s.view_analytic h a b y q hz.1 hz.2).fderiv.continuousAt
  exact (hc.comp (Atlas.Paired.join p).continuous.continuousAt).continuousWithinAt

def piece (hw : tsupport w ⊆ (coord b y).source) (hc : Continuous w)
    (hn : ∀ x,0 ≤ w x) (ht : HasCompactSupport w) : Piece p n where
  box := s.boxOver h a b q W y w
  compact := s.box_compact h a b q W y w hw ht
  F := s.view h a b y q
  L := s.plane h a b q y
  w := w ∘ (coord b y).symm
  point := fun _ hz ↦
    let ht := s.box_patch h a b q W y w hw hz
    (s.view_diff h a b y q ht.1 ht.2).continuousAt.continuousWithinAt
  frame := (s.plane_continuous h a b q y).mono (s.box_patch h a b q W y w hw)
  weight := hc.comp_continuousOn ((coord b y).continuousOn_symm.mono
    (fun _ hz ↦ (s.box_patch h a b q W y w hw hz).1))
  nonneg := fun _ _ ↦ hn _


end Param

end ANNS.ChapterIII.RegularIntegration
