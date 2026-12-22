module

public import ANNSUedaBridge.HardyReciprocal

/-! # ANNS III.3.13. Representing the Schwarzian as a map of weighted Taylor coefficients. -/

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

def curvature : H →L[ℂ] H :=
  (lower (show 1 ≤ 2 by decide)).comp (primitive 1)

def pre (a : H) : H := mul (show 0 < 1 by decide) (curvature a) (invSlope a)

def schwarz (a : H) : H :=
  mul (show 0 < 1 by decide) a (invSlope a) -
    (3/2:ℂ) • mul (show 0 < 1 by decide) (pre a) (pre a)

@[simp] theorem pre_zero : pre 0 = 0 := by simp [pre]
@[simp] theorem schwarz_zero : schwarz 0 = 0 := by simp [schwarz]

theorem pre_eq : ∀ᶠ a : H in 𝓝 0, realize 1 (pre a) =ᶠ[𝓝 0] A (chart a) := by
  filter_upwards [invSlope_eq] with a t
  filter_upwards [t,chart_second a,small] with z v h hz
  rw [← ev_apply _ _ hz,pre,ev_mul,curvature,ContinuousLinearMap.comp_apply,ev_lower,
    ev_apply,ev_apply,A,h,v,div_eq_mul_inv]

theorem schwarz_eq : ∀ᶠ a : H in 𝓝 0, realize 1 (schwarz a) =ᶠ[𝓝 0] S (chart a) := by
  filter_upwards [invSlope_eq,pre_eq] with a h t
  filter_upwards [h,t,chart_third a,small] with z v e r hz
  rw [← ev_apply _ _ hz,schwarz,map_sub,map_smul,ev_mul,ev_mul,
    ev_apply,ev_apply,ev_apply,v,e,S,r,div_eq_mul_inv (realize 1 a z),smul_eq_mul,pow_two]

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
