module

public import ANNSUedaBridge.QuadraticTerms
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # ANNS III.3.12. An integrable envelope in the vertical variable. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory


/-- Envelope for a vertical Fourier coefficient on a long cylinder. -/
def envelope (y : ℝ) : ℝ := Real.exp (-|y|)

theorem envelope_pos (y : ℝ) : 0 < envelope y := Real.exp_pos _
theorem envelope_le (y : ℝ) : envelope y ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
theorem envelope_neg (y : ℝ) : envelope (-y) = envelope y := by simp [envelope]

theorem envelope_integral : Integrable envelope ∧ (∫ y, envelope y) = 2 := by
  have hl : EqOn envelope (fun t => Real.exp (1*t)) (Iic (0:ℝ)) :=
    fun t ht => by simp [envelope,abs_of_nonpos (show t ≤ 0 from ht)]
  have hr : EqOn envelope (fun t => Real.exp (-1*t)) (Ioi (0:ℝ)) :=
    fun t ht => by simp [envelope,abs_of_pos (show 0 < t from ht)]
  have hi : Integrable envelope := by
    rw [← integrableOn_univ,← (show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi)]
    exact ((integrableOn_exp_mul_Iic zero_lt_one 0).congr_fun hl.symm measurableSet_Iic).union
      ((integrableOn_exp_mul_Ioi neg_one_lt_zero 0).congr_fun hr.symm measurableSet_Ioi)
  refine ⟨hi,?_⟩
  rw [← integral_add_compl measurableSet_Iic hi,compl_Iic,
    setIntegral_congr_fun measurableSet_Iic hl,setIntegral_congr_fun measurableSet_Ioi hr,
    integral_exp_mul_Iic zero_lt_one,integral_exp_mul_Ioi neg_one_lt_zero]
  norm_num

/-- A continuous coefficient with a two-sided, integrable majorant. -/
structure Decays (f : ℝ → ℂ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  cont : Continuous f
  le : ∀ y, ‖f y‖ ≤ M * envelope y

theorem Decays.sup (d : Decays f M) (y : ℝ) : ‖f y‖ ≤ M :=
  (d.le y).trans (mul_le_of_le_one_right d.nonneg (envelope_le y))

theorem Decays.reverse (d : Decays f M) : Decays (fun x => f (-x)) M :=
  ⟨d.nonneg,d.cont.comp continuous_neg,fun x => by simpa [envelope_neg] using d.le (-x)⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
