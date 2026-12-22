module

public import ANNSUedaBridge.HermanGermScale

/-! # ANNS III.3.11. A single edge tolerance works after shrinking the germ. -/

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
variable {T W : CircleDeg1Liftˣ} {b₁ b₂ : ℝ → ℝ} {δ : ℝ}
theorem germScale_edge (h : AnalyticAt ℂ F 0) (e : F 0 = 0) (p : HasDerivAt F 0 0)
    (s : 0 < M) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, EdgeJet 5 4 M (germScale δ F) := by
  let C := M * Real.exp (-9) / 13
  have k : 0 < C := by unfold C; positivity
  obtain ⟨r,a,b⟩ := flat_eventually h e p k
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < r/13 by positivity))] with δ l t
  change 0 < δ at l
  change δ < r/13 at t
  have j (z : ℂ) (i : |z.re| ≤ 4) (u : |z.im| ≤ 5+4) : ‖(δ:ℂ)*z‖ < r := by
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos l]
    have v : ‖z‖ ≤ 13 := by linarith [norm_le_abs_re_add_abs_im z]
    exact (mul_le_mul_of_nonneg_left v l.le).trans_lt (by linarith)
  refine ⟨s.le,?_,?_⟩
  · intro z i u
    exact ((b _ (j z i u)).1.comp (f:=fun w : ℂ => (δ:ℂ)*w)
      (analyticAt_const.mul analyticAt_id)).div_const
  intro z i u
  have v : ‖z‖ ≤ 13 := by linarith [norm_le_abs_re_add_abs_im z]
  apply (germScale_le l (b _ (j z i u)).2).trans
  apply (mul_le_mul_of_nonneg_left v k.le).trans
  rw [show C*13 = M * Real.exp (-9) by unfold C; ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [abs_nonneg z.im])) s.le
end Herman
end
end ANNS.ChapterIII.Dynamics
