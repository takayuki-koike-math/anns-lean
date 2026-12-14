module

public import ANNS.ChapterI.CircleEnergy

/-! # Energy of scalar second-order circle operators

The operator `-a D² + b D + c` is rewritten in divergence form, and the
integration-by-parts identity is proved for genuine smooth circle functions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical ComplexConjugate

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def secondOrderCoefficients (a b c : smoothCircle) : Fin 3 → smoothCircle := ![c,b,-a]

theorem smoothOperator_secondOrder (a b c f : smoothCircle) :
    smoothOperator 2 (secondOrderCoefficients a b c) f=
      smoothMultiplyLM c f+smoothMultiplyLM b (smoothDerivative 1 f)-smoothMultiplyLM a (smoothDerivative 2 f) := by
  apply smoothCircle_ext_lift
  intro t
  rw [smoothOperator_coe]
  simp only [CircleOperators.applyOperator,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
    secondOrderCoefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.val_zero,Fin.val_succ,
    iteratedDeriv_zero]
  change c.val (t : AddCircle (2*Real.pi))*f.val (t : AddCircle (2*Real.pi))+
      (b.val (t : AddCircle (2*Real.pi))*iteratedDeriv 1 (fun u : ℝ ↦ f.val (u : AddCircle (2*Real.pi))) t+
      (-a.val (t : AddCircle (2*Real.pi)))*iteratedDeriv 2 (fun u : ℝ ↦ f.val (u : AddCircle (2*Real.pi))) t)=
    c.val (t : AddCircle (2*Real.pi))*f.val (t : AddCircle (2*Real.pi))+
      b.val (t : AddCircle (2*Real.pi))*(smoothDerivative 1 f).val (t : AddCircle (2*Real.pi))-
      a.val (t : AddCircle (2*Real.pi))*(smoothDerivative 2 f).val (t : AddCircle (2*Real.pi))
  rw [smoothDerivative_coe,smoothDerivative_coe]
  ring

theorem smoothSecondOrder_divergence (a b c f : smoothCircle) :
    smoothOperator 2 (secondOrderCoefficients a b c) f=
      -smoothDerivative 1 (smoothMultiplyLM a (smoothDerivative 1 f))+
      smoothMultiplyLM (b+smoothDerivative 1 a) (smoothDerivative 1 f)+smoothMultiplyLM c f := by
  rw [smoothOperator_secondOrder,smoothDerivative_one_multiply,smoothDerivative_comp]
  apply smoothCircle_ext_lift
  intro t
  change c.val (t : AddCircle (2*Real.pi))*f.val (t : AddCircle (2*Real.pi))+
      b.val (t : AddCircle (2*Real.pi))*(smoothDerivative 1 f).val (t : AddCircle (2*Real.pi))-
      a.val (t : AddCircle (2*Real.pi))*(smoothDerivative 2 f).val (t : AddCircle (2*Real.pi))=
    -((smoothDerivative 1 a).val (t : AddCircle (2*Real.pi))*(smoothDerivative 1 f).val (t : AddCircle (2*Real.pi))+
      a.val (t : AddCircle (2*Real.pi))*(smoothDerivative 2 f).val (t : AddCircle (2*Real.pi)))+
    (b.val (t : AddCircle (2*Real.pi))+(smoothDerivative 1 a).val (t : AddCircle (2*Real.pi)))*
      (smoothDerivative 1 f).val (t : AddCircle (2*Real.pi))+c.val (t : AddCircle (2*Real.pi))*f.val (t : AddCircle (2*Real.pi))
  ring

theorem smoothSecondOrder_energy (a b c f : smoothCircle) :
    (inner ℂ (smoothL2 f) (smoothL2 (smoothOperator 2 (secondOrderCoefficients a b c) f))).re=
      (inner ℂ (smoothL2 (smoothDerivative 1 f)) (smoothL2 (smoothMultiplyLM a (smoothDerivative 1 f)))).re+
      (inner ℂ (smoothL2 f) (smoothL2 (smoothMultiplyLM (b+smoothDerivative 1 a) (smoothDerivative 1 f)))).re+
      (inner ℂ (smoothL2 f) (smoothL2 (smoothMultiplyLM c f))).re := by
  rw [smoothSecondOrder_divergence,map_add,map_add,map_neg,inner_add_right,inner_add_right,inner_neg_right,
    smoothDerivative_pairing]
  simp only [pow_one,neg_one_mul,neg_neg,Complex.add_re]

theorem smoothMultiplier_inner_lower (b f g : smoothCircle) :
    -(‖circleMultiplier b‖*‖smoothL2 f‖*‖smoothL2 g‖) ≤
      (inner ℂ (smoothL2 f) (smoothL2 (smoothMultiplyLM b g))).re := by
  rw [smoothL2_multiply]
  have h := (abs_le.mp (Complex.abs_re_le_norm
    (inner ℂ (smoothL2 f) (circleMultiplier b (smoothL2 g))))).1
  have hb := (circleMultiplier b).le_opNorm (smoothL2 g)
  have hi := norm_inner_le_norm (𝕜 := ℂ) (smoothL2 f) (circleMultiplier b (smoothL2 g))
  have hm := mul_le_mul_of_nonneg_left hb (norm_nonneg (smoothL2 f))
  nlinarith

end ANNS.CircleSobolev
