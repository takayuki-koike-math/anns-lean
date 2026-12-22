module

public import ANNSUedaBridge.HermanTheorem

/-! # ANNS III.3.13. Characterization of the iteration by the two inverse operators. -/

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

theorem Valid.identifies (h : Valid w p f δ r) (ha : a ∈ normalized r)
    (hg : Schwarzian.Jet g 1) :
    g =ᶠ[𝓝 0] realize 4 (stepT w p δ a) ↔
      D μ (S g) =ᶠ[𝓝 0] pull (scale δ f) (realize 4 a) := by
  have e := h.equation a ha
  constructor
  · intro v
    have t : Tendsto (R μ) (𝓝 0) (𝓝 0) := by
      simpa only [rot_zero] using (rot_jet μ).analytic.continuousAt.tendsto
    have y := Schwarzian.congr v
    apply EventuallyEq.trans _ e
    filter_upwards [y,t.eventually y] with z m n
    change S g (μ*z) = _ at n
    rw [D,D,n,m]
    rfl
  intro v
  exact hg.ext (h.jet a) one_ne_zero
    (D_injective w.no_root (hg.regular one_ne_zero).schwarzian
      ((h.jet a).regular one_ne_zero).schwarzian (v.trans e.symm))

theorem Valid.fixed_iff (h : Valid w p f δ r) (ha : a ∈ normalized r)
    (hf : Schwarzian.Jet f μ) (hd : δ ≠ 0) (hm : μ ≠ 0) :
    stepT w p δ a = a ↔ Linearizing (scale δ f) μ (realize 4 a) := by
  rw [Schwarzian.fixed_iff (scale_jet hd hf) ha.2 hm,← h.identifies ha ha.2]
  constructor
  · intro e
    rw [e]
  exact fun e => (faithful e).symm

end Schwarzian.Space

/-- Original n⁻² formulation of the last paragraph on p. 568. -/
theorem herman {f : ℂ → ℂ} {μ : ℂ} {c : ℝ} (h : AnalyticAt ℂ f 0)
    (p : f 0 = 0) (d : deriv f 0 = μ) (hm : ‖μ‖ = 1) (hc : 0 < c)
    (hw : ∀ n : ℕ, 1 ≤ n → c * (n:ℝ)^(-2:ℝ) ≤ ‖1-μ^n‖) :
    ∃ h, Linearizing f μ h ∧ ∀ g, Linearizing f μ g → g =ᶠ[𝓝 0] h := by
  refine remark_3_13 h p d (norm_pos_iff.mp (show 0 < ‖μ‖ by rw [hm];exact zero_lt_one)) (c:=c) ⟨hc,fun n hn => ?_⟩
  simpa only [Real.rpow_neg (Nat.cast_nonneg n),Real.rpow_two,div_eq_mul_inv] using hw n hn

end
end ANNS.ChapterIII.Dynamics
