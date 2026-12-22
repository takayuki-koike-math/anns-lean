module

public import ANNSUedaBridge.HardyConvolution

/-! # ANNS III.3.13. Multiplication as a continuous bilinear map. -/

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

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℕ → ℂ}

theorem small : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 1 :=
  continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))

theorem ev_ext (s : ℕ) (p : ∀ z, ∀ h : ‖z‖ < 1, ev s h a = ev s h b) : a = b := by
  refine faithful (s:=s) ?_
  filter_upwards [small] with z hz
  exact p z hz

theorem ev_product (hs : 0 < s) (a b : H) (hz : ‖z‖ < 1) :
    ev s hz (product hs a b) = ev s hz a * ev s hz b := product_eval hs a b hz

def linearProduct (hs : 0 < s) : H →ₗ[ℂ] H →ₗ[ℂ] H :=
  LinearMap.mk₂ ℂ (product hs)
    (fun _ _ _ => ev_ext s fun z hz => by simp only [ev_product,map_add,add_mul])
    (fun _ _ _ => ev_ext s fun z hz => by simp only [ev_product,map_smul,smul_eq_mul,mul_assoc])
    (fun _ _ _ => ev_ext s fun z hz => by simp only [ev_product,map_add,mul_add])
    (fun _ _ _ => ev_ext s fun z hz => by simp only [ev_product,map_smul,smul_eq_mul]; ring)

def mul (hs : 0 < s) : H →L[ℂ] H →L[ℂ] H :=
  (linearProduct hs).mkContinuous₂ (Real.sqrt budget) (product_bound hs)

@[simp] theorem ev_mul (hs : 0 < s) (a b : H) (hz : ‖z‖ < 1) :
    ev s hz (mul hs a b) = ev s hz a * ev s hz b := ev_product hs a b hz

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
