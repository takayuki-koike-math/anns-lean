module

public import ANNS.ChapterIII.CurveWeightForm

/-! # ANNS v1.2 p.516. A metric with unit frames on the given flat factor -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveIntegration

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open KodairaEmbedding KodairaEmbedding.RootForms KodairaEmbedding.MetricTransfer
open HolBundle.Presentation.Hodge
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) {x : X} {m n : ℕ}


open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines

/-- The frames need not be those in the original choice of trivializations. -/
def UnitFrames (v : L.data.Metric) : Prop :=
  ∀ y : X, ∃ a : L.data.Display, y ∈ a.base ∧ ∀ᶠ z in 𝓝 y, v.weight a z = 0

theorem unit_frames [T2Space X] [SecondCountableTopology X] (hf : HasFlatStructure L) :
    ∃ v : L.data.Metric, UnitFrames L v := by
  obtain ⟨Q,⟨j⟩,hu⟩ := (presentation_iff L).mp hf
  obtain ⟨u⟩ := (HolBundle.isomorphic_iff Q L).mpr ⟨j.symm⟩
  refine ⟨transportedMetric u hu.metric,?_⟩
  intro y
  obtain ⟨a,ha,he⟩ := zeroWeight Q hu y
  refine ⟨send u a,ha,?_⟩
  filter_upwards [a.base.isOpen.eventually_mem ha,he] with z hz hez
  exact (transported_weight u hu.metric a hz).trans hez

theorem unit_chern (v : L.data.Metric) (hv : UnitFrames L v) :
    v.chernReal ⊤ = 0 := by
  refine (chern_of_weights L L v v 0 ?_).trans (zero_smul ℝ _)
  intro a y _
  obtain ⟨b,hb,he⟩ := hv y
  refine ⟨b,hb,?_⟩
  rw [zero_smul]
  exact he

open scoped ComplexOrder Matrix

theorem positive_of_chern (h : K.data.Metric) (g : L.data.Metric) {s : ℝ}
    (hs : 0 < s) (hg : g.IsPositive)
    (he : h.chernReal ⊤ = s • reframe L K (g.chernReal ⊤)) : h.IsPositive := by
  intro a y ha
  obtain ⟨b,hb⟩ := L.data.displays_cover y
  have hd := aligned_mem a b ha hb
  have hp := hg (aligned a b) y hd
  rw [h.iCurvature_eq a ha,he,at_smul (X:=TopCat.of X),reframe_at _ a b ha hb,
    smul_comm,← g.iCurvature_eq _ hd,← hp.recover,← pp_smul]
  exact (Fundamental.positive_iff _).mpr (hp.read_pos.smul hs)

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
