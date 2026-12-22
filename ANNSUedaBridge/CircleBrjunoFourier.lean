module

public import ANNSUedaBridge.CircleBrjunoDecay

/-! # ANNS III.3.11. Exact reconstruction on the smaller strip using mathlib's Fourier series. -/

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


theorem Signal.reconstruct (h : Signal F r M) (hd : 0 < d) (hz : z ∈ band (r-d)) :
    HasSum (fun l : ℤ => modeAt F l z) (F z) := by
  let y := z.im
  have l : |y| ≤ r-d := hz
  have b : |y| ≤ r := l.trans (sub_le_self _ hd.le)
  let g := fun x : ℝ => F (x + y * I)
  have u : Periodic g 1 := by
    intro x
    dsimp only [g]
    rw [ofReal_add,ofReal_one,add_right_comm,h.period _ (line_mem b x)]
  have v : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (h.analytic _ (line_mem b x)).continuousAt.comp
      (f := fun v : ℝ => (v:ℂ)+y*I) (by fun_prop)
  let G : C(AddCircle (1:ℝ),ℂ) := ⟨u.lift,by apply continuous_quot_lift; exact v⟩
  have a (n : ℤ) : fourierCoeff (G : AddCircle (1:ℝ) → ℂ) n = modeAt F n (y*I) := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0,h.line n b,zero_add,div_one,one_smul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [wv_real,smul_eq_mul]
    rfl
  have hsum : Summable (fourierCoeff (G : AddCircle (1:ℝ) → ℂ)) := by
    apply Summable.of_norm_bounded ((decay_summable hd).mul_left M)
    intro i
    rw [a]
    exact h.reduced hd (by simpa [band] using l : (y:ℂ)*I ∈ band (r-d)) i
  have e := has_pointwise_sum_fourier_series_of_summable (f := G) hsum (z.re : AddCircle (1:ℝ))
  have ew : G (z.re : AddCircle (1:ℝ)) = F z := by
    change F (z.re + z.im * I) = F z
    rw [re_add_im]
  have he (n : ℤ) : fourierCoeff (G : AddCircle (1:ℝ) → ℂ) n •
      fourier n (z.re : AddCircle (1:ℝ)) = modeAt F n z := by
    rw [a,smul_eq_mul,← wv_real,modeAt,modeAt,mul_comm (_*coeff F n),← mul_assoc,← wv_add]
    unfold y
    rw [re_add_im]
  rw [ew] at e
  simpa only [he] using e

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
