module

public import ANNS.ChapterIII.PoincareModelForms

/-! # ANNS v1.2 p.516. Degree integrals for the same complete linear system before and after taking the root -/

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


open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry HolBundle.Presentation.Hodge
open ANNS.Projective CurveReference WeierstrassPlane
open AnalyticGeometry.CurveIndex AnalyticGeometry.Potentials.FlatLines
open scoped LinearAlgebra.Projectivization

open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines
open AnalyticGeometry.CurveIndex
attribute [local instance] CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1) {r d : ℕ}

variable [MeasurableSpace X] [BorelSpace X] (G : Fundamental.Metric b)
    {σ : H (n+1) →ₗ[ℂ] Global (Line.power L m)} {f : X → Space n} (t : Realizes σ f)

theorem system_integral :
    Hodge.integral G ((Line.power L m).data.asBase t.pulledForm) =
      (m:ℂ) * (algebraicDegree b (Line.cl L) : ℂ) := by
  rw [t.system_chern,chern_degree (Line.power L m) G t.systemMetric,Line.power_class,
    map_nsmul,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]

theorem normalized_system_integral (hm : 0 < m) :
    Hodge.integral G (L.data.asBase ((m:ℝ)⁻¹ • fs L t.immersion)) =
      (algebraicDegree b (Line.cl L) : ℂ) := by
  obtain ⟨h,⟨_,_,he⟩,_⟩ := exact_converse L hm t
  rw [← he,chern_degree L G h]

theorem projective_integrals (hm : 0 < m) :
    Hodge.integral G ((Line.power L m).data.asBase t.pulledForm) =
      (m:ℂ) * Hodge.integral G (L.data.asBase ((m:ℝ)⁻¹ • fs L t.immersion)) := by
  rw [system_integral L b G t,normalized_system_integral L b G t hm]

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
