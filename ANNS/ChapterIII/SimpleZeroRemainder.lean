module

public import ANNS.ChapterIII.LelongPoles
public import ANNS.ChapterIII.DirectionalLogEstimate
public import ANNS.ChapterIII.PshSliceAlgebra

/-! # ANNS III.2.103. Subtract a strictly smaller logarithmic coefficient at a simple zero -/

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

open InnerProductSpace
open scoped Laplacian ENat

variable {f : ℂ → ℂ} {z : ℂ} {w : ℂ → WithBot ℝ} {U : Set ℂ}

theorem simple_zero_bound (hf : AnalyticAt ℂ f z) (ho : analyticOrderAt f z = 1) :
    ∃ C : ℝ,∀ᶠ t in 𝓝[≠] z, f t ≠ 0 ∧ logSqDist z t + C ≤ Real.log (‖f t‖ ^ 2) := by
  obtain ⟨g,hg,hn,he⟩ := (hf.analyticOrderAt_eq_natCast (n := 1)).mp (by simpa using ho)
  have hm := (hg.continuousAt.norm.pow 2).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  let M := Real.log (‖g z‖ ^ 2) - 1
  have hb := hm.eventually (lt_mem_nhds (show M < Real.log (‖g z‖ ^ 2) by unfold M; linarith))
  refine ⟨M,?_⟩
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    hb.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with t ht he' hb' hn'
  have htz := sub_ne_zero.mpr (show t ≠ z from ht)
  simp only [pow_one,smul_eq_mul] at he'
  rw [he',norm_mul,mul_pow,Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr htz))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hn'))]
  exact ⟨mul_ne_zero htz hn',add_le_add_right hb'.le _⟩

theorem strict_remainder (hf : AnalyticAt ℂ f z) (ho : analyticOrderAt f z = 1)
    (hz : f z = 0) (hb : 0 ≤ b) (hc : b < c) (hw : Rate w z c) (M : ℝ) :
    ∀ᶠ t in 𝓝 z,(w + offset b ∘ f) t < (M : WithBot ℝ) := by
  obtain ⟨B,hB⟩ := simple_zero_bound hf ho
  have hB' := eventually_nhdsWithin_iff.mp hB
  have he := eventually_nhdsWithin_iff.mp (hw.strict hc (b*B + M))
  filter_upwards [hB',he] with t ht ht'
  by_cases h : t = z
  · simp [h,hz,offset]
  obtain ⟨hn,hL⟩ := ht h
  rw [Pi.add_apply,Function.comp_apply,offset,ite_eq_right hn]
  have hu := ht' h
  cases hw' : w t with
  | bot => simp
  | coe a =>
    rw [hw',WithBot.coe_lt_coe] at hu
    rw [← WithBot.coe_add,WithBot.coe_lt_coe]
    linarith [mul_le_mul_of_nonneg_left hL hb]

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
