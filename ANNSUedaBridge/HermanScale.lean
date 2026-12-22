module

public import ANNSUedaBridge.HermanContraction

/-! # ANNS III.3.13. Rescaling the initial germ and its Schwarzian. -/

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

def scale (δ : ℂ) (f : ℂ → ℂ) : ℂ → ℂ := R δ⁻¹ ∘ (f ∘ R δ)

theorem scale_jet (u : δ ≠ 0) (hf : Schwarzian.Jet f μ) :
    Schwarzian.Jet (scale δ f) μ := by
  have e : δ⁻¹*(μ * δ) = μ := by field_simp
  simpa only [scale,e] using (rot_jet δ⁻¹).comp (hf.comp (rot_jet δ))

theorem scale_eq (w : Regular f 0) (u : δ ≠ 0) :
    S (scale δ f) =ᶠ[𝓝 0] fun z => δ^2 * S f (δ*z) := by
  have t : Tendsto (R δ) (𝓝 0) (𝓝 0) := by
    simpa only [rot_zero] using (rot_regular (x:=0) u).analytic.continuousAt.tendsto
  filter_upwards [t.eventually w.near] with z v
  rw [scale,chain (rot_regular (inv_ne_zero u)) (v.comp (rot_regular u)),
    chain v (rot_regular u),rot_schwarzian,rot_first,rot_schwarzian,zero_mul,zero_add,add_zero,mul_comm]
  rfl

theorem rescale_transfer (u : δ ≠ 0) (q : Linearizing (scale δ f) μ g) :
    Linearizing f μ (scale δ⁻¹ g) := by
  have h : AnalyticAt ℂ g (R δ⁻¹ 0) := by rw [rot_zero]; exact q.analytic
  have e := h.comp (rot_regular (inv_ne_zero u)).analytic
  have r := (rot_regular (x:= (g ∘ R δ⁻¹) 0) u).analytic
  rw [scale,inv_inv]
  refine ⟨r.comp e,by simp [q.zero],?_,?_⟩
  · rw [deriv_comp _ r.differentiableAt e.differentiableAt,
      deriv_comp _ h.differentiableAt (rot_regular (inv_ne_zero u)).analytic.differentiableAt,
      rot_first,rot_first,rot_zero,q.first,one_mul,mul_inv_cancel₀ u]
  have t : Tendsto (R δ⁻¹) (𝓝 0) (𝓝 0) := by
    simpa only [rot_zero] using (rot_regular (x:=0) (inv_ne_zero u)).analytic.continuousAt.tendsto
  filter_upwards [t.eventually q.equation] with z v
  simp only [scale,comp_apply,R] at v ⊢
  rw [mul_left_comm δ⁻¹ μ,← v,mul_inv_cancel_left₀ u]

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
