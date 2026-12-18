module

public import ANNS.ChapterIII.ExponentialMonodromy
public import ANNS.ChapterIII.PluriharmonicPeriod

/-! # ANNS III.2.79. Unique log-norm coefficient on ℂ∗ with the period formula of Appendix p. 902. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic.Punctured

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

variable {x y z c : ℂ} {f g h : ℂ → ℂ}

theorem split_upstairs (hf : On domain f) :
    ∃ a, Represents f (2*a) := by
  obtain ⟨g,h,hg,hh,he⟩ := exp_pull hf
  obtain ⟨a,hg',hh'⟩ := remove_jump hg (fun z ↦ hh z (mem_univ z)) he
  refine ⟨a,down (fun z ↦ g z - a*z),down (fun z ↦ h z - a*conj z),
    down_analytic hg' ?_,down_anti hh' ?_,?_⟩
  · exact fun z hz ↦ (hg z hz).sub (analyticAt_const.mul analyticAt_id)
  · intro z
    have ht : AntiAt (fun w ↦ conj w) z := by
      unfold AntiAt
      simpa only [starRingEnd_self_apply] using (show AnalyticAt ℂ (fun w ↦ w) z from analyticAt_id)
    exact (hh z (mem_univ z)).sub (ht.mul_left a)
  intro z hz
  have h₁ : f (exp (log z)) = g (log z) + h (log z) := he (mem_univ _)
  rw [exp_log hz] at h₁
  have h₂ : log z + conj (log z) = 2 * logNorm z := by
    rw [Complex.add_conj,ofReal_mul,ofReal_ofNat,log_re,logNorm]
  simp only [down,Function.comp_apply,h₁]
  linear_combination a * h₂

theorem coefficient_represents (hf : On domain f) : Represents f (coefficient f) := by
  obtain ⟨_,hc⟩ := split_upstairs hf
  exact hc.eq_coefficient hf ▸ hc

theorem exercise_2_79 (hf : On domain f) : ∃! c : ℂ, Represents f c :=
  ⟨coefficient f,coefficient_represents hf,fun _ h ↦ h.eq_coefficient hf⟩

theorem split_iff_period (hf : On domain f) : Splits domain f ↔ period f = 0 := by
  refine ⟨fun h ↦ period_zero (h.primitive open_domain),fun h ↦ ?_⟩
  have he := represents_iff.mp (coefficient_represents hf)
  rwa [coefficient,h,zero_div,zero_smul,sub_zero] at he

theorem exact_iff_period (hf : On domain f) : (∃ g, Primitive domain f g) ↔ period f = 0 := by
  refine ⟨period_zero,fun h ↦ ?_⟩
  exact ((split_iff_period hf).mpr h).primitive open_domain

theorem real_iff_period {u : ℂ → ℝ} (hu : On domain (fun z ↦ (u z : ℂ))) :
    RealPart domain u ↔ period (fun z ↦ (u z : ℂ)) = 0 :=
  (exact_iff_real open_domain hu).symm.trans (exact_iff_period hu)

end ANNS.ChapterIII.Pluriharmonic.Punctured
