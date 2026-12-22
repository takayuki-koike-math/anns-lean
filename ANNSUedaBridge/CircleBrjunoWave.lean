module

public import ANNSUedaBridge.CircleBrjunoStrip

/-! # ANNS III.3.11. Complex exponentials and their correspondence with the circle Fourier modes. -/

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


def wv (l : ℤ) (z : ℂ) := Complex.exp (I * ((freq 1 l):ℂ) * z)
theorem wv_hol (l : ℤ) (z : ℂ) : AnalyticAt ℂ (wv l) z :=
  (analyticAt_const.mul analyticAt_id).cexp

theorem wv_real (l : ℤ) (x : ℝ) : wv l x = fourier l (x : AddCircle (1:ℝ)) :=
  (freq_wave 1 l x).symm
theorem wv_add (l : ℤ) (z w : ℂ) : wv l (z+w) = wv l z * wv l w := by
  rw [wv,wv,wv,mul_add,Complex.exp_add]
theorem wv_period (l : ℤ) (z : ℂ) : wv l (z+1) = wv l z := by
  have e := wave_period (show (0:ℝ)<1 by norm_num) l 0
  rw [wv_add,show wv l 1 = 1 by simpa [wv,wave] using e,mul_one]
theorem wv_norm (l : ℤ) (z : ℂ) :
    ‖wv l z‖ = Real.exp (-(2*Real.pi*l) * z.im) := by
  rw [wv,norm_exp]
  simp [freq]
theorem wv_real_norm (l : ℤ) (x : ℝ) : ‖wv l x‖ = 1 := wave_norm _ _
theorem wv_zero (z : ℂ) : wv 0 z = 1 := by simp [wv,freq]
theorem wv_inverse (l : ℤ) (z : ℂ) : wv (-l) z * wv l z = 1 := by
  rw [wv,wv,← Complex.exp_add]
  simp [freq]
theorem wv_flip (l : ℤ) (x : ℝ) : conj (wv l x) = wv (-l) x := by
  rw [wv,wv,← Complex.exp_conj]
  simp [freq,map_ofNat]
theorem gap_wv (l : ℤ) (θ : ℝ) :
    ‖wv l θ - 1‖ = Schroeder.gap (SmallCycles.rot θ) l.natAbs := by
  have h (n : ℕ) : wv n θ = SmallCycles.rot θ ^ n := by
    rw [wv,SmallCycles.rot_real,← Complex.exp_natCast_mul]
    unfold freq
    push_cast
    congr 1
    ring
  rcases Int.eq_nat_or_neg l with ⟨n,rfl|rfl⟩
  · rw [h,Int.natAbs_natCast];rfl
  rw [← wv_flip,← map_one (conj : ℂ →+* ℂ),← map_sub,Complex.norm_conj,h,
    Int.natAbs_neg,Int.natAbs_natCast]
  rfl

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
