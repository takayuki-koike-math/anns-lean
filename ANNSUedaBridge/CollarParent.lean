module

public import ANNSUedaBridge.CollarFactorExtension

/-! # ANNS III.3.12. The analytic map at the preceding scale. -/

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
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}


theorem normalizer_bound (hA : 1 ≤ A) (hz : ‖z‖ < 2) (he : ‖w-1‖ ≤ factor/A) :
    3/4 ≤ ‖1 + z*(w-1)/node A‖ := by
  have ha := zero_lt_one.trans_le hA
  have t : ‖z*(w-1)/node A‖ ≤ 1/4 := by
    rw [norm_div,norm_mul,node_norm ha,div_le_iff₀ (div_pos diameter_pos ha)]
    refine (mul_le_mul hz.le he (norm_nonneg _) (by norm_num)).trans ?_
    rw [diameter,← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right ha]
    linarith [factor_pos]
  have b := norm_sub_le (1+z*(w-1)/node A) (z*(w-1)/node A)
  rw [add_sub_cancel_right,norm_one] at b
  linarith only [t,b]

def parent (A : ℝ) (F J : ℂ → ℂ) (z : ℂ) :=
  z * adjusted A F J z / (1 + z*(adjusted A F J z-1)/node A)

theorem Collar.parent_regular (d : Collar A F J) (hp : Periodic F 1) (h : ‖z‖ < 2) :
    AnalyticAt ℂ (parent A F J) z ∧ ‖parent A F J z‖ ≤ 2*‖z‖ := by
  obtain ⟨a,b,c⟩ := d.adjusted_estimates hp h
  have he := normalizer_bound d.long h c
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) he)
  constructor
  · exact (analyticAt_id.mul a).div (analyticAt_const.add
      ((analyticAt_id.mul (a.sub analyticAt_const)).div_const)) hn
  rw [parent,norm_div,norm_mul,div_le_iff₀ (norm_pos_iff.mpr hn)]
  nlinarith only [mul_le_mul_of_nonneg_left b (norm_nonneg z),
    mul_le_mul_of_nonneg_left he (norm_nonneg z),norm_nonneg z]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
