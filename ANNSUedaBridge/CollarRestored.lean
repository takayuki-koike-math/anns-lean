module

public import ANNSUedaBridge.CollarRay

/-! # ANNS III.3.12. Normalization of the inverse Schröder coordinate on the child. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}
variable {Y : ℝ} {Q : ℂ → ℂ}


def reduced (η A : ℝ) (J H : ℂ → ℂ) (z : ℂ) := centered η A J H z / centered η A J H 0
def restored (η A : ℝ) (J H : ℂ → ℂ) (z : ℂ) := z * reduced η A J H z

theorem Bridge.reduced_reg (d : Bridge η A r G F J H) :
    AnalyticOnNhd ℂ (reduced η A J H) (ball 0 (opening η (height A r))) :=
  fun _ hz => (d.centered_reg.1 _ hz).div_const

theorem Bridge.reduced_zero (d : Bridge η A r G F J H) : reduced η A J H 0 = 1 :=
  div_self d.centered_ne

theorem Bridge.reduced_norm (d : Bridge η A r G F J H) (z : ℂ)
    (e : z ∈ ball (0:ℂ) (opening η (height A r))) : ‖reduced η A J H z‖ ≤ Real.exp (2*A) := by
  rw [reduced,norm_div,show 2*A = A - -A by ring,Real.exp_sub]
  gcongr
  · exact d.centered_reg.2 z e
  · exact d.centered_lower

theorem Bridge.restored_first (d : Bridge η A r G F J H) :
    deriv (restored η A J H) 0 = 1 := by
  have a := (d.reduced_reg _ (mem_ball_self (opening_pos d.data.size _))).differentiableAt
  simpa only [one_mul,zero_mul,add_zero,d.reduced_zero] using!
    ((hasDerivAt_id' (0:ℂ)).mul a.hasDerivAt).deriv

theorem Bridge.restored_slope (d : Bridge η A r G F J H) (z : ℂ) :
    dslope (restored η A J H) 0 z = reduced η A J H z := by
  by_cases hz : z = 0
  · rw [hz,dslope_same,d.restored_first,d.reduced_zero]
  apply mul_left_cancel₀ hz
  rw [Jet.slope,restored,restored,zero_mul,sub_zero]

theorem Bridge.restored_equation (d : Bridge η A r G F J H) :
    ∀ᶠ z in 𝓝 (0:ℂ), restored η A J H (G z) = rot A * restored η A J H z := by
  filter_upwards [d.centered_action] with z hz
  simp only [restored,reduced,← mul_div_assoc,hz]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
