module

public import ANNSUedaBridge.HermanEdgeCauchy

/-! # ANNS III.3.11. Uniform two-derivative control along an arbitrary horizontal slice. -/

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
theorem EdgeJet.slice_bound (a : EdgeJet d 1 M F) (p : |y| ≤ d+1) (l : |x| < 1/2) :
    ‖sliceAt F y x‖ ≤ M * Real.exp (|y|-d) := by
  have t := a.bound (point y x) (by rw [point_re]; linarith) (by rwa [point_im])
  rw [point_im] at t
  exact t.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) a.nonneg)

theorem EdgeJet.slice (a : EdgeJet d 3 M F) (p : |y| ≤ d+1) :
    InnerJet (M * Real.exp (|y|-d)) (sliceAt F y)
      (sliceAt (deriv F) y) (sliceAt (deriv (deriv F)) y) := by
  have u := a.trim (show (1:ℝ) ≤ 3 by norm_num)
  have j : EdgeJet d 2 M (deriv F) := (a.trim (by norm_num : (2:ℝ)+1 ≤ 3)).derivative
  have k := j.trim (show (1:ℝ) ≤ 2 by norm_num)
  have e : EdgeJet d 1 M (deriv (deriv F)) :=
    (j.trim (by norm_num : (1:ℝ)+1 ≤ 2)).derivative
  exact ⟨fun _ l => u.slice_deriv p l,fun _ l => k.slice_deriv p l,
    fun _ l => (e.slice_deriv p l).continuousAt,fun _ l => u.slice_bound p l,
    fun _ l => k.slice_bound p l,fun _ l => e.slice_bound p l⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
