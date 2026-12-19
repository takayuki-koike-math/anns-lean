module

public import ANNS.ChapterIII.SheetPartition

/-! # ANNS III.2.99. Change of variables and L¹ bounds on a single sheet -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Slicing

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Classical ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s : Set E} {F : E → E} {v : E → ℂ}


def weighted (F : E → E) (v : E → ℂ) (x : E) : ℂ :=
  |(fderiv ℝ F x).det| • v x

def sheet (F : E → E) (v : E → ℂ) (u : Set E) : E → ℂ :=
  (F '' u).indicator (v ∘ invFunOn F u)

theorem integral_sheet (hs : MeasurableSet s)
    (h : ∀ z ∈ s,DifferentiableAt ℝ F z) (hi : InjOn F s)
    (hv : IntegrableOn (weighted F v) s μ) :
    Integrable (sheet F v s) μ ∧
    (∫ y, sheet F v s y ∂μ) = (∫ x in s, weighted F v x ∂μ) ∧
    (∫ y, ‖sheet F v s y‖ ∂μ) = ∫ x in s, ‖weighted F v x‖ ∂μ := by
  have hd (x : E) (hx : x ∈ s) := (h x hx).hasFDerivAt.hasFDerivWithinAt (s := s)
  have hm := measurable_image_of_fderivWithin hs hd hi
  have he (x : E) (hx : x ∈ s) : (v ∘ invFunOn F s) (F x) = v x :=
    congrArg v (hi.leftInvOn_invFunOn hx)
  unfold sheet
  refine ⟨(integrable_indicator_iff hm).mpr ?_,?_,?_⟩
  · rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs hd hi]
    exact hv.congr_fun (fun x hx ↦ by simp only [weighted,he x hx]) hs
  · rw [integral_indicator hm,integral_image_eq_integral_abs_det_fderiv_smul μ hs hd hi]
    exact setIntegral_congr_fun hs (fun x hx ↦ by simp only [weighted,he x hx])
  · simp_rw [norm_indicator_eq_indicator_norm]
    rw [integral_indicator hm,integral_image_eq_integral_abs_det_fderiv_smul μ hs hd hi]
    apply setIntegral_congr_fun hs
    intro x hx
    simp [weighted,hi.leftInvOn_invFunOn hx]

end ANNS.ChapterIII.Slicing
