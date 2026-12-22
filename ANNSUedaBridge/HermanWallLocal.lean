module

public import ANNSUedaBridge.HermanWallEnds

/-! # ANNS III.3.11. The differential in the inner strip and off the cut. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
theorem wall_local_blend (i : |z.re-A| < 1) (u : |z.im| < d) :
    wallJoin A d F =ᶠ[𝓝 z] blend A F := by
  have v : Continuous (fun w : ℂ => |w.re-A|) := by fun_prop
  filter_upwards [v.continuousAt.eventually (gt_mem_nhds i),
    continuous_im.abs.continuousAt.eventually (gt_mem_nhds u)] with w a b
  rw [wallJoin,blend,blend,wallClip,sub_re,sub_im,ofReal_re,ofReal_im,sub_zero,
    ite_eq_left (And.intro (le_of_lt a) (le_of_lt b))]

theorem compress_unit (z : ℂ) : compress 1 z = z := by
  apply Complex.ext <;> simp [compress,point]

theorem Slopes.off_ratio (p : Slopes N) (l : 1 ≤ A) (s : 0 ≤ d) (j : EdgeJet d 4 M F)
    (i : -1/12 < z.re) (a : z.re-A < 1/12)
    (w : d+1 < |z.im| ∨ z.re-A < -1/2) :
    LocalRatio 1 (wallBar A d F) (wallDz A d F) (wallJoin A d F) z := by
  refine ⟨1,0,?_,?_⟩
  · apply HasFDerivAt.congr_of_eventuallyEq _ (wall_local_id w)
    refine (hasFDerivAt_id _).congr_fderiv ?_
    ext1 t
    simp [jac_apply]
  rw [compress_unit,p.wall_outside l s j i a (w.imp le_of_lt le_of_lt),mul_zero,zero_mul]
end Herman
end
end ANNS.ChapterIII.Dynamics
