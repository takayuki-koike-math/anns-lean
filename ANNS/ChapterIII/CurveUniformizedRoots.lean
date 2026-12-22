module

public import ANNS.ChapterIII.CurveTypeReference

/-! # ANNS v1.2 pp.516–517, III.2.177–178. A prescribed curvature for every line of positive degree, with a single model -/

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
namespace ANNS.ChapterIII.ComplexGeometry.CurveUniformization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open WeierstrassPlane
open ANNS.ChapterIII.FiberExpansion
open scoped LinearAlgebra.Projectivization

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}

open Atlas Tangent CurveReference CurveIntegration
attribute [local instance] CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1)

open KodairaEmbedding KodairaEmbedding.RootForms KodairaEmbedding.MetricTransfer
open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry.Potentials.FlatLines


/-- The reference line and its metric are chosen before L. -/
def Prescribed (w : Model A) (L : HolBundle.Object A 1) : Prop :=
  let d := algebraicDegree b (Line.cl L)
  let r := number (genus A)
  let M := reference b w
  HasFlatStructure (flatFactor L M r d.toNat) ∧
    ∃ h : L.data.Metric, h.IsPositive ∧ h.chernReal ⊤ =
      ((d:ℝ) / r) • reframe M L ((referenceMetric b w).chernReal ⊤)

theorem prescribed_iff (w : Model A) (L : HolBundle.Object A 1) :
    Prescribed b w L ↔ 0 < algebraicDegree b (Line.cl L) := by
  constructor
  · rintro ⟨_,h,hp,_⟩
    exact degree_of_metric b L h hp
  intro hd
  let d := algebraicDegree b (Line.cl L)
  have he : d = (d.toNat : ℤ) := (Int.toNat_of_nonneg hd.le).symm
  obtain ⟨hf,h,hp,hc⟩ := metric_of_degree b w L (d:=d.toNat) (by omega) he
  refine ⟨hf,h,hp,?_⟩
  have hd' : (d.toNat : ℝ) = (d:ℝ) := by exact_mod_cast he.symm
  rw [hd'] at hc
  exact hc

theorem metric_iff (w : Model A) (L : HolBundle.Object A 1) :
    (∃ h : L.data.Metric, h.IsPositive) ↔ 0 < algebraicDegree b (Line.cl L) := by
  constructor
  · rintro ⟨h,hp⟩
    exact degree_of_metric b L h hp
  intro hd
  obtain ⟨_,h,hp,_⟩ := (prescribed_iff b w L).mpr hd
  exact ⟨h,hp⟩

end ANNS.ChapterIII.ComplexGeometry.CurveUniformization
