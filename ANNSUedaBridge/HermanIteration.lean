module

public import ANNSUedaBridge.HermanNormalized

/-! # ANNS III.3.13. Fixed points, uniqueness and iteration in order four. -/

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

variable {w : Gap μ c}

theorem Valid.fixed (h : Valid w p f δ r) :
    ∃ a ∈ normalized r, stepT w p δ a = a ∧
      (∀ y ∈ normalized r, stepT w p δ y = y → y = a) ∧
        ∀ y ∈ normalized r, Tendsto (fun n : ℕ => (stepT w p δ)^[n] y) atTop (𝓝 a) :=
  h.half.fixed (normalized_closed r) (normalized_ne h.pos.le)

theorem Valid.linearizer (h : Valid w p f δ r) (d : δ ≠ 0)
    (v : Schwarzian.Jet f μ) (m : μ ≠ 0) {a : H}
    (b : a ∈ normalized r) (e : stepT w p δ a = a) :
    Linearizing (scale δ f) μ (realize 4 a) := by
  have t := h.equation a b
  rw [e] at t
  exact (fixed_iff (scale_jet d v) b.2 m).mpr t

theorem iteration (w : Gap μ c) (v : Schwarzian.Jet f μ) (m : μ ≠ 0)
    (hp : HasFPowerSeriesAt (S f) p 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℂ, δ ≠ 0 → ‖δ‖ ≤ r →
      Valid w p f δ r ∧ ∃ a ∈ normalized r, stepT w p δ a = a ∧
        Linearizing (scale δ f) μ (realize 4 a) ∧
        Linearizing f μ (scale δ⁻¹ (realize 4 a)) ∧
        ∀ y ∈ normalized r, Tendsto (fun n : ℕ => (stepT w p δ)^[n] y) atTop (𝓝 a) := by
  obtain ⟨r,hr,t⟩ := contraction w (v.regular m) hp
  refine ⟨r,hr,fun δ d e => ?_⟩
  have h := t δ d e
  obtain ⟨a,b,z,_,l⟩ := h.fixed
  have q := h.linearizer d v m b z
  exact ⟨h,a,b,z,q,rescale_transfer d q,l⟩

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
