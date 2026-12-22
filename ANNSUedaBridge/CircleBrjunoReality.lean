module

public import ANNSUedaBridge.CircleBrjunoInverse
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # ANNS III.3.11. The real condition and symmetry of the coefficients. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}


theorem correction_hol (F : ℂ → ℂ) (θ q : ℝ) (z : ℂ) :
    AnalyticAt ℂ (correction F θ q) z := by
  apply Finset.analyticAt_fun_sum (block q) (f := response F θ)
  intro l _
  exact ((wv_hol l z).mul analyticAt_const).div_const

theorem correction_period (F : ℂ → ℂ) (θ q : ℝ) (z : ℂ) :
    correction F θ q (z+1) = correction F θ q z := by
  simp only [correction,response,modeAt,wv_period]

def OnAxis (F : ℂ → ℂ) : Prop := ∀ x : ℝ, conj (F x) = F x

theorem OnAxis.coefficients (h : OnAxis F) (l : ℤ) :
    conj (coeff F l) = coeff F (-l) := by
  rw [coeff,coeff,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only;rw [map_mul,wv_flip,h x])

theorem OnAxis.correct (h : OnAxis F) (θ q : ℝ) : OnAxis (correction F θ q) := by
  intro x
  rw [correction,map_sum]
  apply Finset.sum_bij (fun l _ => -l) (fun _ hl => block_neg hl)
    (fun _ _ _ _ e => neg_injective e) (fun l hl => ⟨-l,block_neg hl,neg_neg l⟩)
  intro l _
  rw [response,response,modeAt,modeAt,map_div₀,map_mul,map_sub,map_one,
    wv_flip,wv_flip,h.coefficients]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
