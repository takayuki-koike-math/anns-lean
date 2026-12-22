module

public import ANNS.ChapterIII.SeriesBox
public import ANNS.ChapterIII.ProperSingleChart

/-! # ANNS III.2.100. A proper parametrization on a single regular sheet, from compact chart supports. -/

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

open Plurisubharmonic Plurisubharmonic.PotentialCurrent

/-- A single regular parameter chart whose support over the ambient window
stays in a compact subset of the regular locus. -/
structure SheetChart (U : Opens (H n)) : Prop where
  target : (U : Set (H n)) ⊆ (a.coord q).target
  covered : ∀ z,s.project z ∈ (a.coord q).source → a.coord q (s.project z) ∈ U →
    z ∈ (b.coord y).source
  buffer : ∃ L : Set s.domain.space, IsCompact L ∧
    ∀ z,s.project z ∈ (a.coord q).source → a.coord q (s.project z) ∈ U → z ∈ L

def parameterDomain (U : Opens (H n)) : Opens (H p) :=
  Atlas.Potential.region ⟨p,b.coord y⟩
    ⟨s.project ⁻¹' ((a.coord q).source ∩ a.coord q ⁻¹' (U : Set (H n))),
      ((a.coord q).isOpen_inter_preimage U.isOpen).preimage s.continuous⟩

theorem parameter_sub : Substitution (s.viewC h a b y q) (s.parameterDomain h a b q y U) U := by
  refine ⟨fun z hz ↦ ?_,fun _ hz ↦ hz.2.2⟩
  exact Atlas.coord_analytic (b.admitted y) (a.admitted q) (s.regular_map h) _ hz.1 hz.2.1


variable {s h a b q y}

theorem SheetChart.compact (hh : s.SheetChart h a b q y U) (W : Window h a q Ω U) :
    IsCompact (s.overWindow h a q W) := by
  obtain ⟨L,hl,hc⟩ := hh.buffer
  exact hl.of_isClosed_subset (s.over_closed h a q W) (fun t ht =>
    hc t (s.over_source h a q W ht).1 (W.outer (s.over_source h a q W ht).2))

theorem SheetChart.mono (hh : s.SheetChart h a b q y U) (hi : V ≤ U) :
    s.SheetChart h a b q y V := by
  obtain ⟨L,hl,hc⟩ := hh.buffer
  exact ⟨Set.Subset.trans hi hh.target,fun z hz hv => hh.covered z hz (hi hv),
    L,hl,fun z hz hv => hc z hz (hi hv)⟩

theorem SheetChart.upstairs (hh : s.SheetChart h a b q y U)
    (W : Window h a q Ω U) :
    (s.overWindow h a q W : Set s.domain.space) ⊆ (b.coord y).source :=
  fun _ hz ↦ hh.covered _ (s.over_source h a q W hz).1 (W.outer (s.over_source h a q W hz).2)

theorem SheetChart.parameter_compact_set (hh : s.SheetChart h a b q y U)
    (W : Window h a q Ω U) :
    (s.parameterDomain h a b q y U : Set (H p)) ∩ s.viewC h a b y q ⁻¹' W.base =
      b.coord y '' (s.overWindow h a q W : Set s.domain.space) := by
  ext z
  constructor
  · rintro ⟨hz,hw⟩
    have ht : (b.coord y).symm z ∈ s.overWindow h a q W :=
      ⟨_,hw,(a.coord q).left_inv hz.2.1⟩
    exact ⟨_,ht,(b.coord y).right_inv hz.1⟩
  rintro ⟨t,ht,rfl⟩
  have hi := hh.upstairs W ht
  obtain ⟨hs,hu⟩ := s.over_source h a q W ht
  have hb : a.coord q (s.project t) ∈ W.base := by
    change s.project t ∈ (a.coord q).symm '' W.base at ht
    obtain ⟨z,hz,he⟩ := ht
    rwa [← he,(a.coord q).right_inv (W.chart hz)]
  change (b.coord y t ∈ (b.coord y).target ∧ s.project ((b.coord y).symm (b.coord y t)) ∈
    (a.coord q).source ∩ a.coord q ⁻¹' (U : Set (H n))) ∧
    a.coord q (s.project ((b.coord y).symm (b.coord y t))) ∈ W.base
  rw [(b.coord y).left_inv hi]
  exact ⟨⟨(b.coord y).map_source hi,hs,W.outer hu⟩,hb⟩

theorem SheetChart.proper (hh : s.SheetChart h a b q y U) :
    ProperParam (s.viewC h a b y q) (s.parameterDomain h a b q y U) U := by
  refine ⟨s.parameter_sub h a b q y,fun B hc hi ↦ ?_⟩
  let W : Window h a q ⊥ U := ⟨B,hc,empty_subset _,hi,hi.trans hh.target⟩
  rw [hh.parameter_compact_set W]
  exact (hh.compact W).image_of_continuousOn
    ((b.coord y).continuousOn.mono (hh.upstairs W))

end Param

end ANNS.ChapterIII.RegularIntegration
