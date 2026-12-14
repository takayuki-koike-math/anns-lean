module

public import ANNS.ChapterI.CircleChartNormComparison
public import ANNS.ChapterI.CircleSmoothCompletion
public import ANNS.ChapterI.SobolevChoiceEquivalence

/-! # The actual circle Sobolev completion is the Fourier space

The map extends the identity on smooth functions. Its inverse is obtained
from the proved reverse estimate, and the inverse laws hold on the entire
completions by density. The Fourier normalization is explicit in the
preceding norm-comparison module.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.CircleStandard
open CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def periodicSectionEquiv (k : ℕ) : smoothCircle ≃ₗ[ℂ] SmoothPeriodicPreHilbert k :=
  LinearEquiv.ofBijective (smoothPeriodicSection k) (smoothPeriodicSection_bijective k)

def chartPeriodicPreEquiv (k : ℕ) :
    (bundleCover (2*Real.pi)).SobolevPreHilbert (bundlePartition (2*Real.pi)) k ≃ₗ[ℂ]
      SmoothPeriodicPreHilbert k :=
  ((bundleCover (2*Real.pi)).sobolevSectionEquiv (bundlePartition (2*Real.pi)) k).symm.trans
    ((smoothFamilyEquiv (bundleCover (2*Real.pi))).symm.trans (periodicSectionEquiv k))

theorem chartPeriodicPreEquiv_section (k : ℕ) (f : smoothCircle) :
    chartPeriodicPreEquiv k ((bundleCover (2*Real.pi)).sobolevSection (bundlePartition (2*Real.pi)) k
      (smoothFamily (bundleCover (2*Real.pi)) f))=smoothPeriodicSection k f := by
  change periodicSectionEquiv k ((smoothFamilyEquiv (bundleCover (2*Real.pi))).symm
    (((bundleCover (2*Real.pi)).sobolevSectionEquiv (bundlePartition (2*Real.pi)) k).symm
      (((bundleCover (2*Real.pi)).sobolevSectionEquiv (bundlePartition (2*Real.pi)) k)
        (smoothFamilyEquiv (bundleCover (2*Real.pi)) f))))=_
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem chartPeriodicPreEquiv_symm_section (k : ℕ) (f : smoothCircle) :
    (chartPeriodicPreEquiv k).symm (smoothPeriodicSection k f)=
      (bundleCover (2*Real.pi)).sobolevSection (bundlePartition (2*Real.pi)) k
        (smoothFamily (bundleCover (2*Real.pi)) f) :=
  (chartPeriodicPreEquiv k).symm_apply_eq.mpr (chartPeriodicPreEquiv_section k f).symm

def chartPeriodicPreContinuousEquiv (k : ℕ) :
    (bundleCover (2*Real.pi)).SobolevPreHilbert (bundlePartition (2*Real.pi)) k ≃L[ℂ]
      SmoothPeriodicPreHilbert k where
  toLinearEquiv := chartPeriodicPreEquiv k
  continuous_toFun := by
    obtain ⟨c,d,_,_,hb⟩ := circle_chart_fourier_norm_comparison k
    apply ((chartPeriodicPreEquiv k).toLinearMap.mkContinuous d ?_).continuous
    intro s
    obtain ⟨g,rfl⟩ := ((bundleCover (2*Real.pi)).sobolevSection_bijective (bundlePartition (2*Real.pi)) k).2 s
    obtain ⟨f,rfl⟩ := (smoothFamilyEquiv (bundleCover (2*Real.pi))).surjective g
    change ‖chartPeriodicPreEquiv k ((bundleCover (2*Real.pi)).sobolevSection (bundlePartition (2*Real.pi)) k
      (smoothFamily (bundleCover (2*Real.pi)) f))‖ ≤ d*_
    rw [chartPeriodicPreEquiv_section]
    change ‖smoothFourierLM k f‖ ≤ d*‖(bundleCover (2*Real.pi)).sobolevJetLM (bundlePartition (2*Real.pi)) k
      (smoothFamily (bundleCover (2*Real.pi)) f)‖
    simpa only [SmoothBundle.CoordinateCover.sobolev_norm_eq] using (hb f).2
  continuous_invFun := by
    obtain ⟨c,d,_,_,hb⟩ := circle_chart_fourier_norm_comparison k
    apply ((chartPeriodicPreEquiv k).symm.toLinearMap.mkContinuous c ?_).continuous
    intro s
    obtain ⟨f,rfl⟩ := (smoothPeriodicSection_bijective k).2 s
    change ‖(chartPeriodicPreEquiv k).symm (smoothPeriodicSection k f)‖ ≤ c*_
    rw [chartPeriodicPreEquiv_symm_section]
    change ‖(bundleCover (2*Real.pi)).sobolevJetLM (bundlePartition (2*Real.pi)) k
      (smoothFamily (bundleCover (2*Real.pi)) f)‖ ≤ c*‖smoothFourierLM k f‖
    simpa only [SmoothBundle.CoordinateCover.sobolev_norm_eq] using (hb f).1

def chartToPeriodic (k : ℕ) :
    (bundleCover (2*Real.pi)).SobolevSpace (bundlePartition (2*Real.pi)) k →L[ℂ]
      SmoothPeriodicCompletion k := (chartPeriodicPreContinuousEquiv k).toContinuousLinearMap.completion

def periodicToChart (k : ℕ) : SmoothPeriodicCompletion k →L[ℂ]
    (bundleCover (2*Real.pi)).SobolevSpace (bundlePartition (2*Real.pi)) k :=
  (chartPeriodicPreContinuousEquiv k).symm.toContinuousLinearMap.completion

theorem chartToPeriodic_inclusion (k : ℕ) (f : smoothCircle) :
    chartToPeriodic k ((bundleCover (2*Real.pi)).sobolevInclusion (bundlePartition (2*Real.pi)) k
      (smoothFamily (bundleCover (2*Real.pi)) f))=smoothPeriodicInclusion k f := by
  change (chartPeriodicPreContinuousEquiv k).toContinuousLinearMap.completion
    ↑((bundleCover (2*Real.pi)).sobolevSection (bundlePartition (2*Real.pi)) k
      (smoothFamily (bundleCover (2*Real.pi)) f))=↑(smoothPeriodicSection k f)
  rw [ContinuousLinearMap.completion_apply_coe]
  exact congrArg ((↑) : SmoothPeriodicPreHilbert k → SmoothPeriodicCompletion k) (chartPeriodicPreEquiv_section k f)

theorem periodicToChart_inclusion (k : ℕ) (f : smoothCircle) :
    periodicToChart k (smoothPeriodicInclusion k f)=
      (bundleCover (2*Real.pi)).sobolevInclusion (bundlePartition (2*Real.pi)) k
        (smoothFamily (bundleCover (2*Real.pi)) f) := by
  change (chartPeriodicPreContinuousEquiv k).symm.toContinuousLinearMap.completion ↑(smoothPeriodicSection k f)=_
  rw [ContinuousLinearMap.completion_apply_coe]
  exact congrArg ((↑) : (bundleCover (2*Real.pi)).SobolevPreHilbert (bundlePartition (2*Real.pi)) k →
    (bundleCover (2*Real.pi)).SobolevSpace (bundlePartition (2*Real.pi)) k) (chartPeriodicPreEquiv_symm_section k f)

theorem chartToPeriodic_left_inverse (k : ℕ) : LeftInverse (periodicToChart k) (chartToPeriodic k) := by
  intro u
  refine ((bundleCover (2*Real.pi)).sobolevInclusion_dense (bundlePartition (2*Real.pi)) k).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨s,rfl⟩
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv (bundleCover (2*Real.pi))).surjective s
  simp only [smoothFamilyEquiv_apply]
  rw [chartToPeriodic_inclusion,periodicToChart_inclusion]

theorem chartToPeriodic_right_inverse (k : ℕ) : RightInverse (periodicToChart k) (chartToPeriodic k) := by
  intro u
  refine (smoothPeriodicInclusion_dense k).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f,rfl⟩
  rw [periodicToChart_inclusion,chartToPeriodic_inclusion]

def chartPeriodicEquiv (k : ℕ) :
    (bundleCover (2*Real.pi)).SobolevSpace (bundlePartition (2*Real.pi)) k ≃L[ℂ]
      SmoothPeriodicCompletion k where
  toLinearEquiv :=
    { (chartToPeriodic k).toLinearMap with
      invFun := periodicToChart k
      left_inv := chartToPeriodic_left_inverse k
      right_inv := chartToPeriodic_right_inverse k }
  continuous_toFun := (chartToPeriodic k).continuous
  continuous_invFun := (periodicToChart k).continuous

def chartFourierEquiv (k : ℕ) :
    (bundleCover (2*Real.pi)).SobolevSpace (bundlePartition (2*Real.pi)) k ≃L[ℂ] Space k :=
  (chartPeriodicEquiv k).trans (periodicCompletionEquiv k).toContinuousLinearEquiv

theorem chartFourierEquiv_inclusion (k : ℕ) (f : smoothCircle) :
    chartFourierEquiv k ((bundleCover (2*Real.pi)).sobolevInclusion (bundlePartition (2*Real.pi)) k
      (smoothFamily (bundleCover (2*Real.pi)) f))=smoothFourierLM k f := by
  change periodicCompletionEquiv k (chartToPeriodic k _)=_
  rw [chartToPeriodic_inclusion,periodicCompletionEquiv_inclusion]

end ANNS.CircleStandard
