module

public import ANNS.ChapterIII.SliceTransform

/-! # ANNS III.2.114. All constant directional derivatives commute with the one-coordinate solution -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open ANNS.ChapterII.CauchyOperator OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

theorem line_deriv (i : Fin n) (hf : ContDiff ℝ ∞ f) (z v : H n) (w : ℂ) :
    fderiv ℝ ↿(line i f) (z,w) (v,0) = fderiv ℝ f (z + w • e i) v := by
  have h := ((line_joint i hf).differentiable (by simp) (z,w)).hasFDerivAt.comp (f := fun y ↦ (y,w)) z
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z w)
  have h' := (hf.differentiable (by simp) (z+w • e i)).hasFDerivAt.comp (f := fun y ↦ y + w • e i) z
    ((hasFDerivAt_id (𝕜 := ℝ) z).add_const (w • e i))
  exact congrArg (fun T : H n →L[ℝ] ℂ ↦ T v) (h.unique h')

theorem line_jet_compact (i : Fin n) (hk : HasCompactSupport f) (z : H n) :
    HasCompactSupport (fun w : ℂ ↦ fderiv ℝ ↿(line i f) (z,w)) := by
  obtain ⟨K,hK,he⟩ := line_support i hk z
  refine exists_compact_iff_hasCompactSupport.mp ⟨K,hK,fun w hw ↦ ?_⟩
  apply (hasFDerivAt_zero_of_eventually_const 0 ?_).fderiv
  filter_upwards [(isOpen_ball.prod hK.isClosed.isOpen_compl).mem_nhds
    (show (z,w) ∈ ball z 1 ×ˢ Kᶜ from ⟨mem_ball_self one_pos,hw⟩)] with u hu
  exact he _ _ hu.1 hu.2

theorem solveOne_deriv (i : Fin n) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (z v : H n) :
    fderiv ℝ (solveOne i f) z v = solveOne i (fun y ↦ fderiv ℝ f y v) z := by
  obtain ⟨K,hK,he⟩ := line_support i hk z
  let L := ContinuousLinearMap.mul ℝ ℂ
  have hj : ContDiff ℝ 1 ↿(line i f) := (line_joint i hf).of_le (by simp)
  have hd := hasFDerivAt_convolution_right_with_param L (g := line i f)
    isOpen_ball hK he kernel_L1 hj.contDiffOn (z,0) (mem_ball_self one_pos)
  have hc := (hd.comp (f := fun y ↦ (y,(0:ℂ))) z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0:ℂ))).const_smul (Real.pi:ℂ)⁻¹
  have hi := (line_jet_compact i hk z).convolutionExists_right (L.precompR (H n × ℂ))
    kernel_L1 ((hj.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)) 0
  refine Eq.trans (congrArg (fun T : H n →L[ℝ] ℂ ↦ T v) hc.fderiv) ?_
  dsimp only
  rw [smul_apply,ContinuousLinearMap.comp_apply]
  rw [convolution_def,ContinuousLinearMap.integral_apply hi]
  unfold solveOne transform
  rw [convolution_def,smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  change t⁻¹ * (fderiv ℝ ↿(line i f) (z,0-t) (v,0)) = _
  rw [line_deriv i hf]
  rfl

end ANNS.ChapterIII.LocalDolbeault
