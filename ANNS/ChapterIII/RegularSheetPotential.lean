module

public import ANNS.ChapterIII.RegularSheetCover
public import ANNS.ChapterIII.RegularSheetGram
public import ANNS.ChapterIII.PotentialOnResolution

/-! # ANNS III.2.100. Induced integrability rules out an identically infinite pullback on any regular component. -/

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

theorem on_sheet_potential (hg : s.Immersed) (P : Division (coord b)) (i : P.Index)
    (W₀ : Window h a q Ω U)
    (hm : (s.part h a b q W₀ P i).Admissible u)
    (hi₀ : (V : Set (H n)) ⊆ W₀.base)
    (hw₀ : ∀ z,s.project z ∈ (a.coord q).source → a.coord q (s.project z) ∈ V →
      z ∈ tsupport (P.weight i)) (hu : Psh V u) :
    Potential (s.parameterDomain h a b q (P.point i) V) (u ∘ s.viewC h a b (P.point i) q) := by
  let y := P.point i
  let e := Atlas.Paired.join p
  let W := s.parameterDomain h a b q y V
  have hf := s.parameter_sub h a b q y (U := V)
  apply of_dense (proposition_2_83 hu V.isOpen W.isOpen hf.analytic hf.map)
  intro w hw
  rw [_root_.mem_closure_iff]
  intro D ho hd
  let Z := e ⁻¹' (D ∩ (W : Set (H p)))
  have hz : IsOpen Z := (ho.inter W.isOpen).preimage e.continuous
  have hw' : e.symm w ∈ Z := by
    change e (e.symm w) ∈ D ∩ (W : Set (H p))
    rw [e.apply_symm_apply]
    exact ⟨hd,hw⟩
  obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hz.mem_nhds hw')
  let L := Metric.closedBall (e.symm w) r
  have hc : IsCompact L := isCompact_closedBall _ _
  have hs : L ⊆ s.patch h a b q y :=
    fun _ h' ↦ ⟨⟨trivial,(hi h').2.1⟩,(hi h').2.2.1⟩
  have ht : L ⊆ (s.part h a b q W₀ P i).box := by
    intro t ht
    have ht' := hs ht
    exact ⟨(coord b y).symm t,
      ⟨⟨_,hi₀ (hi ht).2.2.2,(a.coord q).left_inv ht'.2⟩,hw₀ _ ht'.2 (hi ht).2.2.2⟩,
      (coord b y).right_inv ht'.1⟩
  have hv := ae_mono (Measure.restrict_mono_set volume ht) hm.finite
  have hv' := Measure.dense_of_ae ((ae_restrict_iff' hc.measurableSet).mp hv)
  obtain ⟨z,hb,hz'⟩ := _root_.mem_closure_iff.mp (hv' (e.symm w)) _
    Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hl : z ∈ L := Metric.ball_subset_closedBall hb
  exact ⟨e z,(hi hl).1,hz' hl (gram_regular (hs hl) hg).ne'⟩

end Param

end ANNS.ChapterIII.RegularIntegration
