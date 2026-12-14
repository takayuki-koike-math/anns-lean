module

public import ANNS.ChapterI.CarlemanIntegration

/-! # Passing to a large real parameter in the integrated Carleman inequality
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Carleman
open Metric

variable {n : ℕ} {Q R : Scalar n} {Y : ℝ → Scalar n}

theorem integral_limit (hc : Continuous Q) (hn : ∀ x,0 ≤ Q x)
    (hi : Integrable Q) (hr : Integrable R)
    (hy : ∀ τ,Integrable (Y τ) ∧ (∫ x,Y τ x) = 0) (C : ℝ)
    (h : ∀ τ : ℝ,1 ≤ τ → C ≤ τ → ∀ x,τ * (Q x + 2 * Y τ x) ≤ R x) :
    Q = 0 := by
  have he : (∫ x,Q x) = 0 := by
    apply le_antisymm _ (integral_nonneg hn)
    by_contra! hpos
    obtain ⟨τ,hτ⟩ := exists_gt (max (max 1 C) ((∫ x,R x) / (∫ x,Q x)))
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (max_lt_iff.mp hτ).imp_left max_lt_iff.mp
    have hu := integral_mono ((hi.add ((hy τ).1.const_mul 2)).const_mul τ) hr (h τ h₁.le h₂.le)
    simp only [Pi.add_apply] at hu
    rw [integral_const_mul,integral_add hi ((hy τ).1.const_mul 2),integral_const_mul,(hy τ).2,
      mul_zero,add_zero] at hu
    exact ((div_lt_iff₀ hpos).mp h₃).not_ge hu
  exact (Continuous.ae_eq_iff_eq volume hc (continuous_const (y := (0:ℝ)))).mp
    ((integral_eq_zero_iff_of_nonneg hn hi).mp he)

end ANNS.Carleman
