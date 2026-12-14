module

public import ANNS.ChapterI.LocalWeakWirtinger
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Zero extension of local L2 data and supported tests

The extension is the indicator of the measurable set, with its actual L2
class. Multiplication by tests supported inside the set ignores the extension.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped SchwartzMap

namespace ANNS.LocalL2Extension

variable {E F : Type*} [MeasurableSpace E]
  [NormedAddCommGroup F]
  {μ : Measure E} {U : Set E} {f : E → F}

def zeroLp (hU : MeasurableSet U) (hf : MemLp f 2 (μ.restrict U)) : Lp F 2 μ :=
  ((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr hf).toLp (U.indicator f)

theorem zeroLp_coe (hU : MeasurableSet U) (hf : MemLp f 2 (μ.restrict U)) :
    (zeroLp hU hf : E → F)=ᵐ[μ] U.indicator f :=
  ((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr hf).coeFn_toLp

theorem zeroLp_agrees (hU : MeasurableSet U) (hf : MemLp f 2 (μ.restrict U)) :
    (zeroLp hU hf : E → F)=ᵐ[μ.restrict U] f := by
  filter_upwards [ae_restrict_of_ae (zeroLp_coe hU hf),ae_restrict_mem hU] with x hx hxU
  rw [hx,indicator_of_mem hxU]

variable [TopologicalSpace E] [NormedSpace ℂ F]

theorem integral_test (hU : MeasurableSet U) (hf : MemLp f 2 (μ.restrict U))
    (φ : E → ℂ) (hφ : tsupport φ ⊆ U) :
    ∫ x,φ x • zeroLp hU hf x ∂μ=∫ x,φ x • f x ∂μ := by
  apply integral_congr_ae
  filter_upwards [zeroLp_coe hU hf] with x hx
  rw [hx]
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU]
  · have hzero : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hxU (hφ h))
    simp only [hzero,zero_smul]

end ANNS.LocalL2Extension
