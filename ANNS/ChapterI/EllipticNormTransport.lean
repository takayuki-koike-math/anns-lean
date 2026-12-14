module

public import ANNS.ChapterI.EllipticEstimateCore

/-! # Transport of an a priori estimate through actual norm equivalences -/

@[expose] public section
noncomputable section
open Set Function

namespace ANNS.EllipticEstimate

variable {V H V' H' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup H'] [NormedSpace ℂ H']

theorem transport (e : V ≃L[ℂ] V') (f : H ≃L[ℂ] H') (j P : V →L[ℂ] H) (j' P' : V' →L[ℂ] H')
    (hj : ∀ v,f (j v)=j' (e v)) (hP : ∀ v,f (P v)=P' (e v))
    {c : ℝ} (hc : 0 < c) (hb : Estimate j' P' c) :
    ∃ C : ℝ,0 < C ∧ Estimate j P C := by
  let A := ‖e.symm.toContinuousLinearMap‖+1
  let B := ‖f.toContinuousLinearMap‖+1
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨A*c*B,by positivity,?_⟩
  intro v
  have he : ‖v‖ ≤ A*‖e v‖ := by
    have H := e.symm.toContinuousLinearMap.le_opNorm (e v)
    simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at H
    exact H.trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (norm_nonneg _))
  have hf (w : H) : ‖f w‖ ≤ B*‖w‖ :=
    (f.toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _))
  have h := hb (e v)
  rw [← hj,← hP] at h
  calc
    ‖v‖ ≤ A*‖e v‖ := he
    _ ≤ A*(c*(‖f (P v)‖+‖f (j v)‖)) := mul_le_mul_of_nonneg_left h hA.le
    _ ≤ A*(c*(B*‖P v‖+B*‖j v‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add (hf _) (hf _)) hc.le) hA.le
    _ = _ := by ring

end ANNS.EllipticEstimate
