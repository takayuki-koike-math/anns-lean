module

public import ANNS.ChapterIII.KodairaMetricRoot

/-! # ANNS v1.2 pp.483–484. Metric and normalized curvature in the converse to Kodaira's theorem -/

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
namespace ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) {x : X} {m n : ℕ}


open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry HolBundle.Presentation.Hodge

variable [T2Space X] [ParacompactSpace X]

theorem power_chern (h : L.data.Metric) (hm : 0 < m) :
    reframe (Line.power L m) L ((powerMetric L h m).chernReal ⊤) =
      (m:ℝ) • h.chernReal ⊤ := by
  have e := root_chern L h (powerMetric L h m) hm
  rw [root_power L h h hm] at e
  rw [e,smul_inv_smul₀ (by positivity)]

theorem unique_positive_root (k : (Line.power L m).data.Metric) (hm : 0 < m)
    (hk : k.IsPositive) :
    ∃! h : L.data.Metric, powerMetric L h m = k ∧ h.IsPositive ∧
      h.chernReal ⊤ = (m:ℝ)⁻¹ • reframe (Line.power L m) L (k.chernReal ⊤) := by
  let g := L.data.metric_exists.some
  exact ⟨rootMetric L g k,⟨power_root L g k hm,root_positive L g k hm hk,root_chern L g k hm⟩,
    fun h hh ↦ root_unique L g h k hm hh.1⟩

theorem exact_converse (hm : 0 < m)
    {F : X → Space n} {σ : H (n+1) →ₗ[ℂ] Global (Line.power L m)}
    (r : Realizes σ F) :
    ∃! h : L.data.Metric, powerMetric L h m = r.systemMetric ∧ h.IsPositive ∧
      h.chernReal ⊤ = (m:ℝ)⁻¹ • fs L r.immersion := by
  let g := L.data.metric_exists.some
  exact ⟨rootMetric L g r.systemMetric,⟨power_root L g _ hm,of_realization L g hm r⟩,
    fun h hh ↦ root_unique L g h _ hm hh.1⟩

end ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms
