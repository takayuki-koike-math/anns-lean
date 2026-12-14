module

public import ANNS.ChapterI.WeakDerivativeOperators
public import ANNS.ChapterI.L2GeneralAverages
public import Mathlib.MeasureTheory.Group.Integral

/-! # Translations preserve actual multidimensional weak derivatives

The Schwartz-test distribution attached to a translated L2 function is
computed by Haar change of variables. The ordinary chain rule commutes
Schwartz derivatives with translations, hence every ordered weak derivative
graph is translation invariant. No weak derivative identity is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory LineDeriv
open scoped ContDiff SchwartzMap

namespace ANNS.WeakJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem schwartz_shift_line (t v : E) (f : 𝓢(E,ℂ)) :
    lineDerivOp v (SchwartzMap.compSubConstCLM ℂ t f)=
      SchwartzMap.compSubConstCLM ℂ t (lineDerivOp v f) := by
  ext x
  change fderiv ℝ (fun y ↦ f (y-t)) x v=fderiv ℝ f (x-t) v
  have h := (f.differentiableAt (x := x-t)).hasFDerivAt.comp x
    (hasFDerivAt_sub_const (𝕜 := ℝ) t)
  have he := h.fderiv
  simp only [Function.comp_def,ContinuousLinearMap.comp_id] at he
  exact congrArg (fun L : E →L[ℝ] ℂ ↦ L v) he

theorem distributionWord_translate (w : List E) (T U : 𝓢'(E,ℂ)) (t : E)
    (h : ∀ φ : 𝓢(E,ℂ),U φ=T (SchwartzMap.compSubConstCLM ℂ (-t) φ)) :
    ∀ φ : 𝓢(E,ℂ),distributionWord w U φ=
      distributionWord w T (SchwartzMap.compSubConstCLM ℂ (-t) φ) := by
  induction w with
  | nil => exact h
  | cons v w ih =>
    intro φ
    change lineDerivOp v (distributionWord w U) φ=
      lineDerivOp v (distributionWord w T) (SchwartzMap.compSubConstCLM ℂ (-t) φ)
    rw [TemperedDistribution.lineDerivOp_apply_apply,TemperedDistribution.lineDerivOp_apply_apply,
      ih,schwartz_shift_line,map_neg]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem lp_distribution_shift (t : E) (u : Lp ℂ 2 μ) (φ : 𝓢(E,ℂ)) :
    Lp.toTemperedDistributionCLM ℂ μ 2 (L2Translations.shift μ t u) φ=
      Lp.toTemperedDistributionCLM ℂ μ 2 u (SchwartzMap.compSubConstCLM ℂ (-t) φ) := by
  simp only [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_apply]
  calc
    (∫ x,φ x • L2Translations.shift μ t u x ∂μ)=∫ x,φ x • u (-t+x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [L2Translations.shift_ae μ t u] with x hx
      rw [hx]
    _ = ∫ x,φ (t+x) • u x ∂μ := by
      rw [← integral_add_left_eq_self (fun x ↦ φ x • u (-t+x)) t]
      simp only [neg_add_cancel_left]
    _ = _ := by
      congr 1
      funext x
      simp only [SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add,add_comm]

theorem weakDerivative_shift (w : List E) (t : E) {u v : Lp ℂ 2 μ}
    (h : (u,v) ∈ (weakDerivative μ w).graph) :
    (L2Translations.shift μ t u,L2Translations.shift μ t v) ∈ (weakDerivative μ w).graph := by
  rw [weakDerivative_graph,mem_weakGraph] at h ⊢
  ext φ
  rw [distributionWord_translate w _ _ t (lp_distribution_shift μ t u),lp_distribution_shift,h]

theorem weakDerivative_mean (w : List E) (ν : Measure E) [IsProbabilityMeasure ν]
    {u v : Lp ℂ 2 μ} (h : (u,v) ∈ (weakDerivative μ w).graph) :
    (L2Translations.mean μ ν u,L2Translations.mean μ ν v) ∈ (weakDerivative μ w).graph :=
  L2Translations.mean_mem_closed_relation μ (weakDerivative μ w).graph
    (weakDerivative_closed μ w) (fun t _ _ ht ↦ weakDerivative_shift μ w t ht) ν h

end ANNS.WeakJets
