module

public import ANNSUedaBridge.CollarIntegralShift

/-! # ANNS III.3.12. Descending the periodic factor to the punctured disk. -/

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


def opening (η Y : ℝ) := η * Real.exp (-(2*Real.pi*Y))

theorem opening_pos (p : ScaleOK η) (Y : ℝ) : 0 < opening η Y := mul_pos p.pos (Real.exp_pos _)

theorem child_inside (h : ScaleOK η) : ‖child η z‖ < opening η Y ↔ Y < z.im := by
  rw [opening,child_norm h.pos,mul_lt_mul_iff_right₀ h.pos,Real.exp_lt_exp,neg_lt_neg_iff,
    mul_lt_mul_iff_right₀ (by positivity)]

theorem child_deck (η : ℝ) (w : ℂ) : child η w = η * deck 1 w := by
  simp [child,deck]

def pre (η : ℝ) (w : ℂ) := representative 1 (w / η)

theorem pre_spec (p : ScaleOK η) (hz : z ≠ 0) :
    0 ≤ (pre η z).re ∧ (pre η z).re < 1 ∧ child η (pre η z) = z := by
  have h := ofReal_ne_zero.mpr p.pos.ne'
  obtain ⟨a,b,c⟩ := representative_spec zero_lt_one (div_ne_zero hz h)
  exact ⟨a,b,by rw [child_deck,pre,c,mul_div_cancel₀ _ h]⟩

theorem pre_upper (p : ScaleOK η) (h : 1 ≤ A) (hz : z ≠ 0)
    (e : ‖z‖ < opening η (height A r)) : Upper A r (pre η z) := by
  obtain ⟨a,b,c⟩ := pre_spec p hz
  exact ⟨by linarith,by linarith,(child_inside p).mp (by rwa [c])⟩

def onDisk (η A : ℝ) (J H : ℂ → ℂ) (z : ℂ) := liftGauge A J H (pre η z)

theorem Bridge.onDisk_eq (d : Bridge η A r G F J H) (p : Upper A r w) :
    onDisk η A J H (child η w) = liftGauge A J H w := by
  have hn := child_ne d.data.size.pos w
  apply d.lift_period (pre_upper d.data.size d.scale.long hn ((child_inside d.data.size).mpr p.high)) p
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr d.data.size.pos.ne')
    (pre_spec d.data.size hn).2.2

end Renormalization
end
end ANNS.ChapterIII.Dynamics
