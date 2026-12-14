module

public import ANNS.ChapterI.GreeneProper
public import Mathlib.Analysis.Normed.Module.Connected

/-! # Connected Euclidean annuli in dimension at least two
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

namespace ANNS.GreeneWu
open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Metric

theorem shell (he : 1 < Module.rank ℝ E) (x : E) {r R : ℝ} (hr : 0 ≤ r) :
    IsPreconnected (ball x R \ closedBall x r) := by
  let F : ℝ × E → E := fun w ↦ x + w.1 • w.2
  have hc : Continuous F := by unfold F; fun_prop
  have heq : F '' (Ioo r R ×ˢ sphere (0 : E) 1) = ball x R \ closedBall x r := by
    ext y
    constructor
    · rintro ⟨⟨t,z⟩,⟨⟨ht,ht'⟩,hz⟩,rfl⟩
      have hn : ‖z‖ = 1 := by simpa using hz
      have hdist : dist (x + t • z) x = t := by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs,
          abs_of_pos (hr.trans_lt ht)]
      exact ⟨mem_ball.mpr (hdist.trans_lt ht'),fun h ↦ ht.not_ge (hdist.symm.trans_le
        (mem_closedBall.mp h))⟩
    · rintro ⟨hy,hy'⟩
      have hu : r < ‖y-x‖ := by simpa only [mem_closedBall,dist_eq_norm,not_le] using hy'
      have hp := hr.trans_lt hu
      refine ⟨(‖y-x‖,‖y-x‖⁻¹ • (y-x)),⟨⟨hu,by
        rwa [← dist_eq_norm]⟩,?_⟩,?_⟩
      · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hp.ne']
      · simp [F,smul_inv_smul₀ hp.ne']
  rw [← heq]
  exact (isPreconnected_Ioo.prod (isPathConnected_sphere he (0 : E) zero_le_one).isConnected.2).image
    F hc.continuousOn

end ANNS.GreeneWu
