module

public import ANNS.ChapterI.DistributionRealizations
public import ANNS.ChapterI.LaplacianSobolev

/-! # Actual bounded scalar coefficients on L2 and tempered distributions

Bounded temperate coefficients preserve L2 representatives. An inverse
coefficient recovers the original distribution, with the cancellation proved
on the actual multiplication operators.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function MeasureTheory TemperedDistribution
open scoped SchwartzMap

namespace ANNS.BoundedDistributionMultipliers

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def lp (μ : Measure E) {a : E → ℂ} (ha : MemLp a ⊤ μ) (u : Lp F 2 μ) : Lp F 2 μ := ha.toLp a • u

theorem lp_distribution (μ : Measure E) [μ.IsAddHaarMeasure] {a : E → ℂ} (ht : a.HasTemperateGrowth)
    (ha : MemLp a ⊤ μ) (u : Lp F 2 μ) :
    Lp.toTemperedDistributionCLM F μ 2 (lp μ ha u)=
      smulLeftCLM F a (Lp.toTemperedDistributionCLM F μ 2 u) :=
  Lp.toTemperedDistribution_smul_eq ht ha u

theorem sobolev_zero_mul {a : E → ℂ} (ht : a.HasTemperateGrowth)
    (ha : MemLp a ⊤ volume) {u : 𝓢'(E,F)} (hu : MemSobolev 0 2 u) :
    MemSobolev 0 2 (smulLeftCLM F a u) := by
  obtain ⟨f,hf⟩ := memSobolev_zero_iff.mp hu
  rw [hf]
  exact memSobolev_zero_iff.mpr ⟨lp volume ha f,(lp_distribution volume ht ha f).symm⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem inverse_cancel {a b : E → ℂ} (ha : a.HasTemperateGrowth)
    (hb : b.HasTemperateGrowth) (hab : ∀ x,a x*b x=1) (u : 𝓢'(E,F)) :
    smulLeftCLM F b (smulLeftCLM F a u)=u := by
  rw [smulLeftCLM_smulLeftCLM_apply ha hb]
  have he : a*b=(fun _ ↦ (1 : ℂ)) := funext hab
  rw [he,smulLeftCLM_const,one_smul]

end ANNS.BoundedDistributionMultipliers
