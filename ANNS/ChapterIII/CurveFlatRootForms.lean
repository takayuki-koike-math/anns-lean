module

public import ANNS.ChapterIII.CurveFlatPowerMetric

/-! # ANNS v1.2 p.516. The r-th root on L has curvature d/r times the curvature on M -/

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


variable [T2Space X] [ParacompactSpace X] (M : HolBundle.Object A 1) {r d : ℕ}

theorem ratio_on_original (g : M.data.Metric) (hr : 0 < r)
    (k : (Line.power L r).data.Metric) (hk : k.IsPositive)
    (e : k.chernReal ⊤ = (d:ℝ) • reframe M (Line.power L r) (g.chernReal ⊤)) :
    ∃! h : L.data.Metric, powerMetric L h r = k ∧ h.IsPositive ∧
      h.chernReal ⊤ = (r:ℝ)⁻¹ • reframe (Line.power L r) L (k.chernReal ⊤) ∧
      h.chernReal ⊤ = ((d:ℝ) / r) • reframe M L (g.chernReal ⊤) := by
  obtain ⟨h,⟨he,hp,hc⟩,_⟩ := unique_positive_root L k hr hk
  refine ⟨h,⟨he,hp,hc,?_⟩,?_⟩
  · rw [hc,e,reframe_smul,reframe_trans,smul_smul,div_eq_mul_inv,mul_comm]
  · intro h' he'
    exact (root_unique L h h' k hr he'.1).trans (root_unique L h h k hr he).symm

/-- H lives on L^r, obtained from the metric on M^d ⊗ F via u. -/
theorem comparison_for_iso (g : M.data.Metric) (hg : g.IsPositive) (hr : 0 < r)
    (hd : 0 < d) (v : (flatFactor L M r d).data.Metric) (hv : UnitFrames (flatFactor L M r d) v)
    (u : (Line.tensor (Line.power M d) (flatFactor L M r d)).data.Iso (Line.power L r).data) :
    let k := transportedMetric u (metricMF M (flatFactor L M r d) d g v)
    k.IsPositive ∧ k.chernReal ⊤ = (d:ℝ) • reframe M (Line.power L r) (g.chernReal ⊤) ∧
      ∃! h : L.data.Metric, powerMetric L h r = k ∧ h.IsPositive ∧
        h.chernReal ⊤ = (r:ℝ)⁻¹ • reframe (Line.power L r) L (k.chernReal ⊤) ∧
        h.chernReal ⊤ = ((d:ℝ) / r) • reframe M L (g.chernReal ⊤) := by
  let F := flatFactor L M r d
  have hk := positiveMF_transfer (Line.power L r) M F d g v u hd hg hv
  have he := chernMF_transfer (Line.power L r) M F d g v u hv
  exact ⟨hk,he,ratio_on_original L M g hr _ hk he⟩

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
