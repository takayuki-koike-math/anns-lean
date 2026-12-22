module

public import ANNS.ChapterIII.LogNormPeriod

/-! # ANNS III.2.79. The period is complex-linear on pluriharmonic functions and annihilates global splittings. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic.Punctured

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

variable {x y z c : ℂ} {f g h : ℂ → ℂ}

theorem integrable (hf : On domain f) : CircleIntegrable (fun z ↦ D f z 1) 0 1 := by
  apply ContinuousOn.circleIntegrable zero_le_one
  intro z hz
  exact ((del_smooth (hf z (circle_subset hz)).1).continuousAt.clm_apply
    (continuousAt_const (y := (1:ℂ)))).continuousWithinAt

theorem period_sub (hf : On domain f) (hg : On domain g) : period (f-g) = period f - period g := by
  unfold period
  rw [← circleIntegral.integral_sub (integrable hf) (integrable hg)]
  apply circleIntegral.integral_congr zero_le_one
  intro z hz
  exact sub_D ((hf z (circle_subset hz)).1.differentiableAt (by norm_num))
    ((hg z (circle_subset hz)).1.differentiableAt (by norm_num)) _

theorem period_smul (hf : On domain f) (c : ℂ) : period (c • f) = c * period f := by
  unfold period
  rw [← circleIntegral.integral_const_mul]
  apply circleIntegral.integral_congr zero_le_one
  intro z hz
  exact scale_D c ((hf z (circle_subset hz)).1.differentiableAt (by norm_num)) _

def coefficient (f : ℂ → ℂ) : ℂ := period f / (Real.pi * I)

def Represents (f : ℂ → ℂ) (c : ℂ) : Prop :=
  ∃ g h, AnalyticOnNhd ℂ g domain ∧ (∀ z ∈ domain, AntiAt h z) ∧
    ∀ z ∈ domain, f z = g z + h z + c * logNorm z

theorem represents_iff : Represents f c ↔ Splits domain (f - c • logNorm) := by
  constructor
  · rintro ⟨g,h,hg,hh,he⟩
    exact ⟨g,h,hg,hh,fun z hz ↦ sub_eq_iff_eq_add.mpr (he z hz)⟩
  rintro ⟨g,h,hg,hh,he⟩
  exact ⟨g,h,hg,hh,fun _ hz ↦ sub_eq_iff_eq_add.mp (he hz)⟩

theorem Represents.period_formula (hc : Represents f c) (hf : On domain f) :
    period f = c * (Real.pi * I) := by
  have hs := represents_iff.mp hc
  have h := period_zero (hs.primitive open_domain)
  rw [period_sub hf (fun z hz ↦ (logNorm_pluri _ hz).smul c),
    period_smul logNorm_pluri,logNorm_period,sub_eq_zero] at h
  exact h

theorem Represents.eq_coefficient (hc : Represents f c) (hf : On domain f) : c = coefficient f := by
  rw [coefficient,hc.period_formula hf,mul_div_cancel_right₀ _ (mul_ne_zero
    (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero)]

end ANNS.ChapterIII.Pluriharmonic.Punctured
