module

public import ANNSUedaBridge.HermanRowsWindow

/-! # ANNS III.3.11. Uniform Cauchy estimates on nested disks. -/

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
variable {A H M N r u v y x : ℝ} {z w a b c d : ℂ}
  {F G J U : ℂ → ℂ} {f g h : ℝ → ℂ}
/-- A holomorphic function controlled on a closed disk, with
no requirements outside. -/
structure DiskJet (H M : ℝ) (F : ℂ → ℂ) : Prop where
  nonneg : 0 ≤ M
  reg : ∀ z : ℂ, ‖z‖ ≤ H → AnalyticAt ℂ F z
  bound : ∀ z : ℂ, ‖z‖ ≤ H → ‖F z‖ ≤ M

theorem DiskJet.smaller (d : DiskJet H M F) (a : r ≤ H) : DiskJet r M F :=
  ⟨d.nonneg,fun z h => d.reg z (h.trans a),fun z h => d.bound z (h.trans a)⟩

theorem DiskJet.derivative (d : DiskJet H M F) : DiskJet (H-1) M (deriv F) := by
  refine ⟨d.nonneg,fun z h => (d.reg z (by linarith)).deriv,?_⟩
  intro z h
  have w (y : ℂ) (u : y ∈ closedBall z 1) : ‖y‖ ≤ H := by
    rw [mem_closedBall,dist_eq_norm] at u
    linarith [norm_le_norm_sub_add y z]
  rw [← div_one M]
  refine norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1) ?_
    (fun y hy => d.bound y (w y (sphere_subset_closedBall hy)))
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball _ one_ne_zero]
  exact fun y hy => (d.reg y (w y hy)).differentiableAt.differentiableWithinAt
end Herman
end
end ANNS.ChapterIII.Dynamics
