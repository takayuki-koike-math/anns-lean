module

public import ANNS.ChapterIII.RegularSheetPotential
public import ANNS.ChapterIII.InducedSeries

/-! # ANNS III.2.100. The regular sheet carries the ordinary pullback of the potential current. -/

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

variable {s h a b q y} {u : H n → WithBot ℝ}

theorem InducedL1.regular_chart (hm : s.InducedL1 h a b q U u)
    (hg : s.Immersed) (hu : Psh U u)
    (hx : x ∈ regularPart R A) (hq : x ∈ (a.coord q).source) (hz : a.coord q x ∈ U) :
    ∃ (y : s.domain.space) (V : Opens (H n)), a.coord q x ∈ V ∧ V ≤ U ∧
      s.SheetChart h a b q y V ∧
      Potential (s.parameterDomain h a b q y V) (u ∘ s.viewC h a b y q) := by
  obtain ⟨P,hP⟩ := hm
  obtain ⟨i,L,hl,hh,hc⟩ := s.chart_at h a b q P hx hq
  let D := L ⊓ U
  have hd : a.coord q x ∈ D := ⟨hl,hz⟩
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (D.isOpen.mem_nhds hd)
  let V : Opens (H n) := ⟨Metric.ball (a.coord q x) r,Metric.isOpen_ball⟩
  let W : Window h a q V U := ⟨_,isCompact_closedBall _ _,Metric.ball_subset_closedBall,
    fun _ ht => (he ht).2,fun _ ht => hh.target (he ht).1⟩
  have hv : V ≤ U := W.inner.trans W.outer
  have hv' : V ≤ L := fun _ ht => (he (Metric.ball_subset_closedBall ht)).1
  exact ⟨P.point i,V,Metric.mem_ball_self hr,hv,hh.mono hv',
    on_sheet_potential hg P i W ((hP le_rfl W).1 i) W.inner
      (fun t ht h' => hc t ht (hv' h')) (hu.mono hv)⟩

end Param

end ANNS.ChapterIII.RegularIntegration
