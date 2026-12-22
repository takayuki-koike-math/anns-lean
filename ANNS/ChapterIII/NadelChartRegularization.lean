module

public import ANNS.ChapterIII.NadelLowerScale
public import ANNS.ChapterIII.MollifiedMatrixBound

/-! # ANNS III.2.134. From scalar regularization on a chart to bundle regularization, with zero loss -/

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

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge CauchyRiemann
open Bundle
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
open Bidegree Bidegree.WithFrame DisplayProbe
open scoped TensorProduct
open HodgeVolume Atlas Atlas.Pure
open OneOne Bidegree.FiberHodge
open scoped ComplexOrder
open Matrix
variable {b : A.Pure n} (g : Fundamental.Metric b)
    {d : OpenPartialHomeomorph X (H n)} (hd : A.Admits ⟨n,d⟩)
    (hs : ∀ y,y ∈ d.source) (e : P.Frame ⊤)

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

include hd hs in
theorem chart_ac : (dV g).map d ≪ volume.restrict d.target := by
  have h : Continuous d := continuous_iff_continuousAt.mpr fun y ↦ d.continuousAt (hs y)
  have he := IsVolume.restrict_eq (dV_spec g) hd
  rw [eq_univ_of_forall hs,Measure.restrict_univ] at he
  rw [he,HodgeVolume.patch,AEMeasurable.map_map_of_aemeasurable h.aemeasurable
    (d.continuousOn_symm.aemeasurable d.open_target.measurableSet)]
  have hh : d ∘ d.symm =ᵐ[(weighted g d).restrict d.target] id := by
    filter_upwards [ae_restrict_mem d.open_target.measurableSet] with z hz
    exact d.right_inv hz
  rw [Measure.map_congr hh,Measure.map_id]
  exact (withDensity_absolutelyContinuous _ _).restrict _

open Plurisubharmonic
variable {s : P.SingularMetric} {f : H n → ℝ} {w : H n → WithBot ℝ} {F : ℕ → H n → ℝ}

theorem chart_regularization
    (hw : s.weight (P.display ⟨n,d⟩ hd e) =ᵐ[dV g] f ∘ d)
    (hF : Representation.Regularizes d.target f w (fun v ↦ (OneOne.h (1:Mat n) v v).re) F) :
    Hodge.Regularizes g s (lowerScale g d)
      (fun j ↦ fullLine hd hs e (F j) (hF.smooth j).contDiffOn) (fun _ _ ↦ 0) := by
  refine ⟨?_,?_,?_⟩
  · refine increasing_metrics (P.display ⟨n,d⟩ hd e) (global_display hd hs e)
      (F := F) (fun j ↦ (hF.smooth j).contDiffOn) s g
      (fun z hz ↦ hF.decreases z hz.1) ?_
    have hc : Continuous d := continuous_iff_continuousAt.mpr fun y ↦ d.continuousAt (hs y)
    filter_upwards [hw,ae_of_ae_map hc.aemeasurable ((chart_ac g hd hs).ae_le
      hF.metric_limit)] with y hy hh
    rw [hy]
    exact hh
  · exact ⟨fun _ ↦ continuous_const,fun _ _ ↦ le_rfl,
      ⟨fun _ ↦ 0,continuous_const,fun _ _ ↦ le_rfl⟩,ae_of_all _ fun _ ↦ tendsto_const_nhds⟩
  intro j
  apply lower_of_hessian
  intro z hz
  have hm := (hF.matrix_bound PosSemidef.one j hz).add (lowerScale_bound g hd hz)
  simpa only [Pi.sub_apply,sub_zero,sub_add_sub_cancel] using hm

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
