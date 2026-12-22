module

public import ANNSUedaBridge.HermanPullback

/-! # ANNS III.3.13. The exact operator, with joint strict derivative zero at scale zero. -/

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

namespace Schwarzian.Space
open Schroeder

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℂ → ℂ} {p : Schroeder.Series}

variable {δ : ℂ} {r : ℝ} {U : Set H} {T : H → H}

variable (w : Gap μ c)

def middle (p : Schroeder.Series) (u : Params) : H := solveD w 1 (rhs p u)

def operator (p : Schroeder.Series) (u : Params) : H := solveS (middle w p u)

@[simp] theorem middle_zero (p : Schroeder.Series) (b : H) : middle w p (0,b) = 0 := by
  rw [middle,rhs_zero,map_zero]

@[simp] theorem operator_zero (p : Schroeder.Series) (b : H) : operator w p (0,b) = center 0 := by
  rw [operator,middle_zero,solveS_zero]

theorem strict_middle (hp : 0 < p.radius) (b : H) :
    HasStrictFDerivAt (middle w p) (0 : Params →L[ℂ] H) (0,b) := by
  refine replaceStrict ((solveD w 1).hasStrictFDerivAt.comp _ (strict_rhs hp b)) ?_
  apply ContinuousLinearMap.ext
  intro x
  simp

theorem strict_operator (hp : 0 < p.radius) (b : H) :
    HasStrictFDerivAt (operator w p) (0 : Params →L[ℂ] H) (0,b) := by
  have t : HasStrictFDerivAt solveS triple (middle w p (0,b)) := by
    rw [middle_zero]
    exact strict_solveS
  refine replaceStrict (t.comp _ (strict_middle w hp b)) ?_
  apply ContinuousLinearMap.ext
  intro x
  simp

theorem operator_jet (p : Schroeder.Series) (u : Params) :
    Schwarzian.Jet (realize 4 (operator w p u)) 1 := solveS_jet _

theorem operator_eq (h : Regular f 0) (hp : HasFPowerSeriesAt (S f) p 0) (b : H) :
    ∀ᶠ u in 𝓝 ((0:ℂ),b), u.1 ≠ 0 → realize 4 u.2 0 = 0 →
      D μ (S (realize 4 (operator w p u))) =ᶠ[𝓝 0] pull (scale u.1 f) (realize 4 u.2) := by
  have e : Tendsto (middle w p) (𝓝 ((0:ℂ),b)) (𝓝 0) := by
    simpa only [middle_zero] using (strict_middle w hp.radius_pos b).continuousAt.tendsto
  have t : Tendsto (R μ) (𝓝 0) (𝓝 0) := by
    simpa only [rot_zero] using (show AnalyticAt ℂ (R μ) 0 from (rot_jet μ).analytic).continuousAt.tendsto
  filter_upwards [e.eventually solveS_eq,pullback h hp b] with u r y
  intro d z
  apply EventuallyEq.trans _ ((D_solveD w 1 (rhs p u)).trans (y d z))
  filter_upwards [r,t.eventually r] with x h₁ h₂
  change μ^2 * S (realize 4 (solveS (middle w p u))) (R μ x) -
    S (realize 4 (solveS (middle w p u))) x = _
  rw [h₁,h₂]
  rfl

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
