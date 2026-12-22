module

public import ANNSUedaBridge.CollarGauge

/-! # ANNS III.3.12. Exact one-periodicity of the pulled-back quotient. -/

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
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}
variable {Y : ℝ} {Q : ℂ → ℂ}


theorem Bridge.pull_step (d : Bridge η A r G F J H) (e : Upper A r w)
    (e' : Upper A r (w-1)) :
    pull A J H (w-1) = rot (-1/A : ℝ) * pull A J H w := by
  have t := d.branch e
  have u := d.branch e'
  have p := d.data.collar.parent_action d.data.period t.strip
    (show -1/16 < (invFun J (w-1)).re by linarith [u.strip.1])
    (by rw [t.equation,u.equation]) (d.scale.off t.high) (d.scale.off u.high)
  rw [← d.equation e,p]
  rfl

theorem Bridge.gauge_step (d : Bridge η A r G F J H) (e : Upper A r w)
    (e' : Upper A r (w-1)) :
    gauge A J H (w-1) = gauge A J H w := by
  have t := rot_norm ((-1/A : ℝ) : Angles)
  have u : rot (-1/A : ℝ) ≠ 0 := norm_ne_zero_iff.mp (t.trans_ne one_ne_zero)
  rw [gauge,gauge,d.pull_step e e',sub_eq_add_neg,deck_add,deck_minus,
    ← mul_assoc,mul_comm (rot _),mul_div_mul_right _ _ u]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
