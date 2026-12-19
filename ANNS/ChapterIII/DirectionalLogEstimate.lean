module

public import ANNS.ChapterIII.TaylorGrowth

/-! # ANNS III.2.102. A direction realizing the order and exclusion of every larger logarithmic coefficient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

open Oka (HolGerm)
open Oka.HolGerm VanishingOrder Poles
open scoped ENat Weierstrass
variable [NormedSpace ℂ E] [FiniteDimensional ℂ E] {k m : ℕ} {f : E → ℂ}

variable [Nontrivial E]

theorem direction_factor (hf : AnalyticAt ℂ f x) (hk : pointOrder (Oka.germAt f x hf) = k) :
    ∃ v : E, v ≠ 0 ∧ ∃ g : ℂ → ℂ,AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 0,f (line x v t) = t^k * g t := by
  obtain ⟨v,hv,he⟩ := nonzero_direction hk
  rw [Oka.germAt,radial_fun] at he
  have h : analyticOrderAt (f ∘ line x v) 0 = k := by
    rw [show f ∘ line x v = (fun z ↦ f (z+x)) ∘ ray v from
      funext fun t ↦ by simp [line,ray,add_comm]]
    exact he
  have ha := hf.comp_of_eq (line_analytic x v 0) (line_zero x v)
  obtain ⟨g,hg,hn,he'⟩ := ha.analyticOrderAt_eq_natCast.mp h
  refine ⟨v,hv,g,hg,hn,?_⟩
  filter_upwards [he'] with t ht
  simpa only [Function.comp_apply,smul_eq_mul,sub_zero] using ht

theorem direction_lower (hf : AnalyticAt ℂ f x) (hk : pointOrder (Oka.germAt f x hf) = k) :
    ∃ v : E,v ≠ 0 ∧ ∃ M : ℝ,∀ᶠ t in 𝓝[≠] (0:ℂ),
      (↑((k : ℝ) * logSqDist 0 t + M) : WithBot ℝ) ≤ single (f (line x v t)) := by
  obtain ⟨v,hv,g,hg,hn,he⟩ := direction_factor hf hk
  have hm := (hg.continuousAt.norm.pow 2).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  let M := Real.log (‖g 0‖ ^ 2) - 1
  have hb := hm.eventually (lt_mem_nhds (show M < Real.log (‖g 0‖ ^ 2) by unfold M; linarith))
  refine ⟨v,hv,M,?_⟩
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    hb.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with t ht he' hb' hn'
  rw [he',single,ite_eq_right (mul_ne_zero (pow_ne_zero k ht) hn'),WithBot.coe_le_coe,
    norm_mul,norm_pow,mul_pow,Real.log_mul
      (by exact pow_ne_zero _ (pow_ne_zero k (norm_ne_zero_iff.mpr ht)))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn')),← pow_mul,mul_comm k,
    pow_mul,Real.log_pow _ k,logSqDist,sub_zero]
  exact add_le_add_right hb'.le _

theorem rate_at_most_order (hf : AnalyticAt ℂ f x)
    (hk : pointOrder (Oka.germAt f x hf) = k) (h : Rate (single ∘ f) x c) : c ≤ (k:ℝ) := by
  by_contra! hlt
  obtain ⟨v,hv,M,hm⟩ := direction_lower hf hk
  obtain ⟨t,ht,h'⟩ := (hm.and ((h.line hv).strict hlt M)).exists
  exact ht.not_gt h'

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
