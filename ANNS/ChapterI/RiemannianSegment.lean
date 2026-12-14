module

public import ANNS.ChapterI.RiemannianChartNormal

/-! # Estimate Riemannian distance along chart segments in a fixed tangent norm
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.RiemannianCutoff
open Metric Manifold

open scoped Bundle ENNReal NNReal
variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Fin n → ℝ) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
local notation "I" => 𝓘(ℝ,Fin n → ℝ)
variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
local notation "E" => (Fin n → ℝ)
local notation "F" => TangentSpace I
variable [IsRiemannianManifold 𝓘(ℝ,Fin n → ℝ) M]

omit [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)] in
theorem segment_bound (x : M) {z w : E}
    (h : ∀ a ∈ segment ℝ z w,a ∈ (extChartAt I x).target ∧
      ‖backward x a ∘L (frame (n := n) x).toContinuousLinearMap‖ < 2) :
    dist ((extChartAt I x).symm z) ((extChartAt I x).symm w) ≤
      2 * ‖(frame (n := n) x).symm (w-z)‖ := by
  let η := ContinuousAffineMap.lineMap (R := ℝ) z w
  let γ := (extChartAt I x).symm ∘ η
  have hη (t) (ht : t ∈ Icc 0 1) : η t ∈ segment ℝ z w := by
    rw [segment_eq_image_lineMap]
    exact ⟨t,ht,by simp [η,ContinuousAffineMap.coe_lineMap_eq]⟩
  have hs : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ,E) 1 η (Icc 0 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact η.contDiff.contDiffOn
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [← edist_dist,IsRiemannianManifold.out («I» := I)]
  refine le_trans (riemannianEDist_le_pathELength (γ := γ)
    ((contMDiffOn_extChartAt_symm x).comp hs (fun t ht ↦ (h _ (hη t ht)).1))
    (by simp [γ,η,ContinuousAffineMap.coe_lineMap_eq]) (by simp [γ,η,ContinuousAffineMap.coe_lineMap_eq]) zero_le_one) ?_
  have he (c : ℝ≥0∞) : c = ∫⁻ _ : ℝ in Icc 0 1,c := by simp
  rw [pathELength_eq_lintegral_mfderivWithin_Icc,he (ENNReal.ofReal _)]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hd : mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t =
      (mfderivWithin 𝓘(ℝ,E) I (extChartAt I x).symm (range I) (η t)) ∘L
        (mfderivWithin 𝓘(ℝ) 𝓘(ℝ,E) η (Icc 0 1) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (h _ (hη t ht)).1
    · exact hs.mdifferentiableOn one_ne_zero t ht
    · simp
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have he' : mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t 1 = backward x (η t) (w-z) := by
    rw [hd]
    change backward x (η t) (mfderivWithin 𝓘(ℝ) 𝓘(ℝ,E) η (Icc 0 1) t 1) = _
    rw [mfderivWithin_eq_fderivWithin,
      fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one _ ht) η.differentiableAt]
    have hv : fderiv ℝ η t 1 = w-z := by simp [η]
    change backward x (η t) (fderiv ℝ η t 1) = _
    rw [hv]
  rw [he',← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  let T := frame (n := n) x
  have hh := (backward x (η t) ∘L T.toContinuousLinearMap).le_of_opNorm_le
    (h _ (hη t ht)).2.le (T.symm (w-z))
  simpa only [T,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using hh

end ANNS.RiemannianCutoff
