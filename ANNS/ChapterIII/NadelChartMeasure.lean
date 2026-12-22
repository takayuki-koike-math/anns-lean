module

public import ANNS.ChapterIII.NadelRepresentative
public import ANNS.ChapterIII.GlobalHermitianVolume
public import ANNS.ChapterIII.NadelMass

/-! # ANNS III.2.134. Null sets and volume in a centered chart -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)

theorem ofLp_volume {n : ℕ} :
    QuasiMeasurePreserving (space (Fin (n+1))).symm volume volume := by
  let e := (space (Fin (n+1))).symm
  let := e.isAddHaarMeasure_map volume
  refine ⟨e.continuous.measurable.aemeasurable,?_⟩
  rw [Measure.isAddLeftInvariant_eq_smul (Measure.map e volume) volume]
  exact Measure.smul_absolutelyContinuous

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {b : A.Pure k} (g : Fundamental.Metric b)

theorem chart_measure (hs : ∀ y, y ∈ c.e.source) :
    (dV g).map c.e = (weighted g c.e).restrict c.e.target := by
  have h : Continuous c.e := continuous_iff_continuousAt.mpr fun y ↦ c.e.continuousAt (hs y)
  have e : c.e.source = univ := eq_univ_of_forall hs
  have he := IsVolume.restrict_eq (dV_spec g) c.admitted
  rw [e,Measure.restrict_univ] at he
  rw [he,HodgeVolume.patch,AEMeasurable.map_map_of_aemeasurable h.aemeasurable
    (c.e.continuousOn_symm.aemeasurable c.e.open_target.measurableSet)]
  have hh : c.e ∘ c.e.symm =ᵐ[(weighted g c.e).restrict c.e.target] id := by
    filter_upwards [ae_restrict_mem c.e.open_target.measurableSet] with z hz
    exact c.e.right_inv hz
  rw [Measure.map_congr hh,Measure.map_id]

theorem chart_ae (hs : ∀ y, y ∈ c.e.source) {Q : X → Prop}
    (hq : ∀ᵐ z ∂volume.restrict (imageOpen c : Set _), Q (parameter c z)) :
    ∀ᵐ y ∂dV g, Q y := by
  have ha : ∀ᵐ z ∂volume.restrict c.e.target, Q (c.e.symm z) := by
    rw [ae_restrict_iff' c.e.open_target.measurableSet]
    have he := ofLp_volume (n := n) |>.ae
      ((ae_restrict_iff' (imageOpen c).isOpen.measurableSet).mp hq)
    filter_upwards [he] with w hw hw'
    have hy : (space (Fin (n+1))).symm w ∈ imageOpen c := by
      change space _ ((space _).symm w) ∈ c.e.target
      rwa [ContinuousLinearEquiv.apply_symm_apply]
    simpa only [parameter,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] using hw hy
  have h : Continuous c.e := continuous_iff_continuousAt.mpr fun y ↦ c.e.continuousAt (hs y)
  have hc : (dV g).map c.e ≪ volume.restrict c.e.target := by
    rw [chart_measure c g hs]
    exact (withDensity_absolutelyContinuous _ _).restrict _
  filter_upwards [ae_of_ae_map h.aemeasurable (hc.ae_le ha)] with y hy
  simpa only [c.e.left_inv (hs y)] using hy

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
