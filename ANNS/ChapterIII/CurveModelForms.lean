module

public import ANNS.ChapterIII.CurveTorusPullback

/-! # ANNS v1.2 p.516. Forms of degrees d on the sphere and on the elliptic curve -/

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

theorem sphere_prescribed (s : A.Biholo (standard 1)) (hd : 0 < d)
    (hL : algebraicDegree b (Line.cl L) = (d : ℤ)) :
    HasFlatStructure (flatFactor L (sphereLine s) 1 d) ∧
      ∃ h : L.data.Metric, h.IsPositive ∧ h.chernReal ⊤ = (d:ℝ) • fs L (immersion s) := by
  obtain ⟨e,hg⟩ := sphere_reference b s
  obtain ⟨hf,h,hp,hc⟩ := prescribed_chern L b (sphereLine s) (r:=1) (by decide)
    hd (by simpa using e) hL _ hg
  exact ⟨hf,h,hp,by rw [hc,sphere_chern,Nat.cast_one,div_one]⟩

/-- The map in the pullback formula is exactly the plane cubic parametrization. -/
theorem elliptic_prescribed (Λ : PeriodPair) (e : A.Biholo (torusAtlas Λ)) (hd : 0 < d)
    (hL : algebraicDegree b (Line.cl L) = (d : ℤ)) :
    A.ProperEmbedding (standard 2) (parametrization Λ ∘ e.e) ∧
    range (parametrization Λ ∘ e.e) = cubic Λ ∧
    HasFlatStructure (flatFactor L (ellipticLine Λ e) 3 d) ∧
      ∃ h : L.data.Metric, h.IsPositive ∧ h.chernReal ⊤ =
        ((d:ℝ) / 3) • fs L ((param_immersion Λ).comp (immersion e)) := by
  obtain ⟨he,hi⟩ := elliptic_embedding Λ e
  obtain ⟨eq,hg⟩ := elliptic_reference b Λ e
  obtain ⟨hf,h,hp,hc⟩ := prescribed_chern L b (ellipticLine Λ e) (r:=3) (by decide)
    hd (by simpa using eq) hL _ hg
  exact ⟨he,hi,hf,h,hp,by rw [hc,elliptic_chern,Nat.cast_ofNat]⟩

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
