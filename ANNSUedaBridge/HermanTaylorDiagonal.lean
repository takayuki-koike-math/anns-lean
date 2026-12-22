module

public import ANNSUedaBridge.HermanTaylorDisk

/-! # ANNS III.3.11. The second coefficient from divided differences at the center. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r d K C : ℝ}
/-- The diagonal value of the iterated divided difference. -/
theorem slope_twice (p : AnalyticAt ℂ F w) :
    deriv (dslope F w) w = deriv (deriv F) w / 2 := by
  let g := dslope F w
  have j : (fun z => (z-w)*g z + F w) = F := by
    funext z
    rw [← smul_eq_mul]
    exact (congrArg (· + F w) (sub_smul_dslope F w z)).trans (sub_add_cancel _ _)
  have e : deriv F =ᶠ[𝓝 w] (fun z => g z + (z-w)*deriv g z) := by
    filter_upwards [p.eventually_analyticAt] with z h
    have t := (((hasDerivAt_id' z).sub_const w).mul
      (show AnalyticAt ℂ g z from h.dslope w).differentiableAt.hasDerivAt).add_const (F w)
    simp only [Pi.mul_apply] at t
    rw [j,one_mul] at t
    exact t.deriv
  have h : AnalyticAt ℂ g w := p.dslope w
  have b := h.differentiableAt.hasDerivAt.add
    (((hasDerivAt_id' w).sub_const w).mul h.deriv.differentiableAt.hasDerivAt)
  have a := (b.congr_of_eventuallyEq e).deriv
  rw [sub_self,zero_mul,one_mul,add_zero] at a
  rw [a]
  change deriv g w = _
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
