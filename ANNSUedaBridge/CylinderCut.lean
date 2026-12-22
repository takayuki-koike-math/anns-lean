module

public import ANNSUedaBridge.CylinderKernel

/-! # ANNS III.3.12. Smooth profiles on the two sides of a seam. -/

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
open scoped ContDiff
open Complex


def rise (x : ℝ) := Real.smoothTransition (10*x + 4)

theorem rise_left (hx : x ≤ -2/5) : rise x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem rise_right (hx : -3/10 ≤ x) : rise x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem rise_smooth : ContDiff ℝ ∞ rise := by
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)

theorem rise_deriv_left (hx : x < -2/5) : deriv rise x = 0 := by
  have h : rise =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
    (gt_mem_nhds hx).mono (fun _ h => rise_left h.le)
  exact h.deriv_eq.trans (deriv_const _ _)

theorem rise_deriv_right (hx : -3/10 < x) : deriv rise x = 0 := by
  have h : rise =ᶠ[𝓝 x] fun _ => (1:ℝ) :=
    (lt_mem_nhds hx).mono (fun _ h => rise_right h.le)
  exact h.deriv_eq.trans (deriv_const _ _)

def slopeCut (x : ℝ) : ℂ := deriv rise x / (2:ℂ)
def valueCut (x : ℝ) : ℂ := rise x * (1 - (rise (x-1/5) : ℂ))

theorem valueCut_agrees (x : ℝ) :
    slopeCut x = 0 ∨ valueCut x = (rise x : ℂ) := by
  rcases lt_or_ge (-3/10:ℝ) x with hx | hx
  · left
    simp [slopeCut,rise_deriv_right hx]
  right
  simp [-one_div,valueCut,rise_left (show x - 1/5 ≤ -2/5 by linarith)]

theorem cuts_off (hx : 2/5 < |x|) : slopeCut x = 0 ∧ valueCut x = 0 := by
  rcases lt_abs.mp hx with h | h
  · simp [-one_div,slopeCut,valueCut,rise_deriv_right (show -3/10 < x by linarith),
      rise_right (show -3/10 ≤ x - 1/5 by linarith)]
  simp [-one_div,slopeCut,valueCut,rise_deriv_left (show x < -2/5 by linarith),
    rise_left (show x ≤ -2/5 by linarith)]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
