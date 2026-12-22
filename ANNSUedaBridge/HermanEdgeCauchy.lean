module

public import ANNSUedaBridge.HermanEdgeBounds

/-! # ANNS III.3.11. Cauchy estimates that preserve the vertical majorant. -/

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
theorem EdgeJet.derivative (p : EdgeJet d (r+1) M F) : EdgeJet d r M (deriv F) := by
  refine ⟨p.nonneg,fun z i j => (p.reg z (by linarith) (by linarith)).deriv,?_⟩
  intro z i j
  rw [← div_one (M * _)]
  apply norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1)
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    intro w q
    obtain ⟨a,b,_⟩ := edge_ball i j q
    exact (p.reg w a b).differentiableAt.differentiableWithinAt
  intro w q
  obtain ⟨a,b,t⟩ := edge_ball i j (sphere_subset_closedBall q)
  exact (p.bound _ a b).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) p.nonneg)

theorem EdgeJet.slice_deriv (p : EdgeJet d 1 M F) (l : |y| ≤ d+1) (h : |x| < 1/2) :
    HasDerivAt (sliceAt F y) (sliceAt (deriv F) y x) x := by
  have b := (p.reg (point y x) (by rw [point_re];linarith) (by rwa [point_im])).differentiableAt.hasDerivAt
  have e : HasDerivAt (fun z : ℂ => F (z + y*I))
      (deriv F (point y x)) x := by
    simpa only [comp_def,mul_one] using b.comp (x:ℂ) ((hasDerivAt_id' _).add_const ((y:ℂ)*I))
  exact e.comp_ofReal
end Herman
end
end ANNS.ChapterIII.Dynamics
