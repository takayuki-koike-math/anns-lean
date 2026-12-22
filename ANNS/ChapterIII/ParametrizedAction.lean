module

public import ANNS.ChapterIII.ProperTestPull
public import ANNS.ChapterIII.PairedLebesgue

/-! # ANNS III.2.100. Evaluation on a proper regular sheet and the normalization of its ordinary pushforward -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace ProperParam

open PotentialCurrent Hypersurface OneOne

variable (h : ProperParam F W Ω) {v' : H p → WithBot ℝ} {g : H n → ℝ}

def value (_h : ProperParam F W Ω) (g : H n → ℝ) (η : Field (Test Ω) n) :=
  ∫ z in (W : Set _), (g (F z) : ℂ) *
    sample (fderiv ℂ F z) (Frame.ev (F z) η)

theorem sample_top (η : Field (Test Ω) n) {z : H p} (hz : z ∈ W) :
    sample (fderiv ℂ F z) (Frame.ev (F z) η) =
      (2:ℂ)^p * topTest 1 (h.pullTest η) z := by
  rw [sample_apply,complex_density,topTest_apply _ _ hz,h.pullTest_apply _ hz,one_mul,include_ev]
  rfl

theorem scalar_action (hg : LocallyIntegrableOn (g ∘ F) W MeasureTheory.volume)
    (η : Field (Test Ω) n) :
    h.value g η = (2:ℂ)^p *
      action W (regular MeasureTheory.volume W (lift (g ∘ F)) ⊗ₜ[ℂ] 1) (h.pullTest η) := by
  have hl : LocallyIntegrableOn (lift (g ∘ F)) W MeasureTheory.volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp hg
  rw [action_pure,regular_apply _ hl]
  have eq : ∀ z ∉ W,lift (g ∘ F) z * topTest 1 (h.pullTest η) z = 0 := by
    intro z hz
    rw [show topTest 1 (h.pullTest η) z = 0 from (topTest _ _).zero_on_compl hz,mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero eq,← integral_const_mul,value]
  apply setIntegral_congr_fun W.isOpen.measurableSet
  intro z hz
  dsimp only
  rw [h.sample_top η hz,mul_left_comm]
  rfl

theorem scalar_type (T : Current W) :
    T ⊗ₜ[ℂ] (1 : Alg p) ∈ forms (Current W) p 0 0 := by
  simpa only [word_zero,mul_one] using pure_mem T (0 : Fin 0 → H p) (0 : Fin 0 → H p)

theorem restriction_action (hu : Potential W (u ∘ F)) (η : Field (Test Ω) n) :
    Complex.I * h.value (realValue u) (onTests Ω .hol (onTests Ω .anti η)) =
      (2:ℂ)^p * action W (current W (u ∘ F)) (h.pullTest η) := by
  rw [h.scalar_action (g := realValue u) hu.integrable,h.derivative,h.derivative,mul_left_comm]
  exact congrArg ((2:ℂ)^p * ·) (Frame.dd_apply (scalar_type _) _).symm

end ProperParam

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
