module

public import ANNS.ChapterIII.CurveModelForms
public import ANNS.ChapterIII.PoincareCurvePositivity

/-! # ANNS v1.2 p.516. The descended disk form for a given line of degree d -/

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
open AnalyticGeometry.CurveIndex
attribute [local instance] CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1) {r d : ℕ}

open Tangent FubiniStudy PoincareDescent
variable {Y : Type} [TopologicalSpace Y] {p : Y → X} (hp : IsCoveringMap p)
    (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] in
theorem disk_chern_at (i : X) {z : H 1}
    (hz : z ∈ ((PoincareDescent.pure hp u).coord i).target) :
    realAt ((canonicalMetric b hp u).chernReal ⊤) (diskFrame b hp u i)
      (((PoincareDescent.pure hp u).coord i).symm z) =
        (2 * Real.pi)⁻¹ • omegaCoeff (-1) 2 z := by
  let c := (PoincareDescent.pure hp u).coord i
  have ha : c.symm z ∈ (diskFrame b hp u i).base :=
    ⟨c.map_target hz,c.map_target hz⟩
  rw [chern_at (canonical b) _ _ ha,Metric.iCurvature]
  have he : (diskFrame b hp u i).e (c.symm z) = z := c.right_inv hz
  rw [he,curvature_original b hp u i hz]

theorem disk_prescribed (hd : 0 < d) (hL : algebraicDegree b (Line.cl L) = (d : ℤ)) :
    1 < genus A ∧ HasFlatStructure (flatFactor L (canonical b) (2 * genus A - 2) d) ∧
      ∃ h : L.data.Metric, h.IsPositive ∧ h.chernReal ⊤ =
        ((d:ℝ) / (2 * (genus A:ℝ) - 2)) •
          reframe (canonical b) L ((canonicalMetric b hp u).chernReal ⊤) ∧
        ∀ (i : X) (z : H 1), z ∈ ((PoincareDescent.pure hp u).coord i).target →
          realAt (reframe L (canonical b) (h.chernReal ⊤)) (diskFrame b hp u i)
            (((PoincareDescent.pure hp u).coord i).symm z) =
              ((d:ℝ) / (2 * (genus A:ℝ) - 2)) • ((2 * Real.pi)⁻¹ • omegaCoeff (-1) 2 z) := by
  obtain ⟨he,hr,hg⟩ := disk_reference_nat b hp u
  obtain ⟨hf,h,hpos,hc⟩ := prescribed_chern L b (canonical b) hr hd he hL _ hg
  have e : ((2 * genus A - 2 : ℕ) : ℝ) = 2 * (genus A : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  rw [e] at hc
  refine ⟨disk_genus b hp u,hf,h,hpos,hc,?_⟩
  intro i z hz
  rw [hc,reframe_smul,reframe_trans,reframe_self,at_smul (X:=TopCat.of X),
    disk_chern_at b hp u i hz]

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
