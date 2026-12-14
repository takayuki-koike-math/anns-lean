module

public import ANNS.ChapterI.CompactSmoothL2Jets
public import Mathlib.Analysis.Distribution.TemperedDistribution

/-! # Canonical L² partials are actual distributional derivatives

Compact smooth functions are Schwartz functions. Mathlib's proved
integration-by-parts identity therefore identifies every ordered derivative,
and hence every canonical multiindex, with the corresponding derivative of
the embedded L² function. The distribution topology here is mathlib's
pointwise topology, which is sufficient for passing to Sobolev limits.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory LineDeriv
open scoped ContDiff SchwartzMap

namespace ANNS.WeakJets
open SmoothFields SmoothPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def schwartzWord : List E → 𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ)
  | [] => ContinuousLinearMap.id ℂ _
  | v :: w => (lineDerivOpCLM ℂ 𝓢(E,ℂ) v).comp (schwartzWord w)

def distributionWord : List E → 𝓢'(E,ℂ) →L[ℂ] 𝓢'(E,ℂ)
  | [] => ContinuousLinearMap.id ℂ _
  | v :: w => (lineDerivOpCLM ℂ 𝓢'(E,ℂ) v).comp (distributionWord w)

theorem schwartzWord_coe (w : List E) (f : 𝓢(E,ℂ)) :
    (schwartzWord w f : E → ℂ)=word w f := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    funext x
    change fderiv ℝ (schwartzWord w f) x v=fderiv ℝ (word w f) x v
    rw [ih]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem distributionWord_schwartz (w : List E) (f : 𝓢(E,ℂ)) :
    distributionWord w (SchwartzMap.toTemperedDistributionCLM E ℂ μ f)=
      SchwartzMap.toTemperedDistributionCLM E ℂ μ (schwartzWord w f) := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    change lineDerivOp v (distributionWord w (SchwartzMap.toTemperedDistributionCLM E ℂ μ f))=_
    rw [ih]
    exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq _ _

def compactSchwartz (f : compactSubmodule E) : 𝓢(E,ℂ) :=
  f.property.toSchwartzMap (SmoothFields.smooth E ℂ f.val)

variable {n m : ℕ} (b : Fin n → E)

theorem partialL2_eq_schwartz (α : MultiIndex n m) (f : compactSubmodule E) :
    partialL2 b μ α f=(schwartzWord ((canonicalWord α).map b) (compactSchwartz f)).toLp 2 μ := by
  apply Lp.ext
  filter_upwards [partialL2_ae b μ α f,
    (schwartzWord ((canonicalWord α).map b) (compactSchwartz f)).coeFn_toLp 2 μ] with x hx hy
  rw [hx,hy]
  exact (congrFun (schwartzWord_coe ((canonicalWord α).map b) (compactSchwartz f)) x).symm

theorem partialL2_zero_eq_schwartz (f : compactSubmodule E) :
    partialL2 b μ (zeroIndex n) f=(compactSchwartz f).toLp 2 μ := by
  apply Lp.ext
  filter_upwards [partialL2_ae b μ (zeroIndex n) f,(compactSchwartz f).coeFn_toLp 2 μ] with x hx hy
  rw [hx,hy]
  exact congrFun (partial_zero b f) x

theorem partialL2_distribution (α : MultiIndex n m) (f : compactSubmodule E) :
    Lp.toTemperedDistributionCLM ℂ μ 2 (partialL2 b μ α f)=
      distributionWord ((canonicalWord α).map b)
        (Lp.toTemperedDistributionCLM ℂ μ 2 (partialL2 b μ (zeroIndex n) f)) := by
  rw [partialL2_eq_schwartz μ b α f,partialL2_zero_eq_schwartz μ b f]
  simp only [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_toLp_eq]
  exact (distributionWord_schwartz μ _ _).symm

theorem lp_distribution_injective : Injective (Lp.toTemperedDistributionCLM ℂ μ 2) :=
  LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := μ))

end ANNS.WeakJets
