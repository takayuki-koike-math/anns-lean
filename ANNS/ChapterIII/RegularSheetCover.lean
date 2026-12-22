module

public import ANNS.ChapterIII.RegularSheetChart
public import ANNS.ChapterIII.SeriesTrace

/-! # ANNS III.2.100. A positive partition weight singles out a chart around each regular point. -/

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


variable (P : Division (coord b))

theorem chart_at (hx : x ∈ regularPart R A) (hq : x ∈ (a.coord q).source) :
    ∃ (i : P.Index) (U : Opens (H n)), a.coord q x ∈ U ∧
      s.SheetChart h a b q (P.point i) U ∧
      ∀ z,s.project z ∈ (a.coord q).source → a.coord q (s.project z) ∈ U →
        z ∈ tsupport (P.weight i) := by
  obtain ⟨z,hz⟩ := s.image.ge hx
  change s.project z = x at hz
  obtain ⟨i,hi⟩ : ∃ i,P.weight i z ≠ 0 := by
    by_contra! h
    have hsum := P.one z
    simp only [h] at hsum
    exact one_ne_zero (hsum.unique hasSum_zero)
  have hu : IsOpen (Function.support (P.weight i)) :=
    isOpen_ne_fun (P.weights.continuous i) continuous_const
  obtain ⟨L,ho,he⟩ := s.embedding.isInducing.isOpen_iff.mp hu
  change s.project ⁻¹' L = Function.support (P.weight i) at he
  have hxL : x ∈ L := by
    rw [← hz]
    exact (show z ∈ s.project ⁻¹' L from he.symm ▸ (show z ∈ Function.support (P.weight i) from hi))
  let V := Atlas.Potential.region ⟨n,a.coord q⟩ ⟨L,ho⟩
  have hs (w) (hw : s.project w ∈ (a.coord q).source) (hv : a.coord q (s.project w) ∈ V) :
      w ∈ tsupport (P.weight i) := by
    apply subset_tsupport
    rw [← he]
    have hj : (a.coord q).symm (a.coord q (s.project w)) ∈ L := hv.2
    rwa [(a.coord q).left_inv hw] at hj
  refine ⟨i,V,Atlas.mem_coords (a := ⟨n,a.coord q⟩) hq hxL,⟨fun _ hw => hw.1,?_,
    _,P.weights.compact i,hs⟩,hs⟩
  intro w hw hv
  have he' := P.weights.inside i (hs w hw hv)
  rwa [Atlas.Paired.source] at he'

end Param

end ANNS.ChapterIII.RegularIntegration
