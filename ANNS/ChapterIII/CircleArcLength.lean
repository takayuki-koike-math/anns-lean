module

public import ANNS.ChapterIII.CircleWindow
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Dynamics.Ergodic.Ergodic

/-! # Null sets and derivative estimates for the circle map

Length on the circle is measured in turns. The projection can be either
the quotient onto ℝ/ℤ or the exponential onto U(1).
-/

@[expose] public section

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace ANNS.ChapterIII.Dynamics.Denjoy

noncomputable section

private theorem image_length {K : ℝ≥0} {s : Set ℝ} {u : ℝ → ℝ} (h : LipschitzOnWith K u s) :
    volume (u '' s) ≤ (K : ℝ≥0∞) * volume s := by
  simpa only [hausdorffMeasure_real, ENNReal.rpow_one] using
    h.hausdorffMeasure_image_le (zero_le_one : (0:ℝ) ≤ 1)

private theorem null_image {u : ℝ → ℝ} (h : ContDiff ℝ 1 u) {a b : ℝ}
    (hab : a ≤ b) {s : Set ℝ} (hs : s ⊆ Icc a b) (hv : volume s = 0) :
    volume (u '' s) = 0 := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
    h.continuous_deriv_one.nnNorm.continuousOn
  have hl := (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ => h.differentiable one_ne_zero x) (fun _ hi => hz hi)
  exact nonpos_iff_eq_zero.mp ((image_length (hl.mono hs)).trans (by rw [hv, mul_zero]))

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} {P : ℝ → T} {g : T → T}

theorem lift_measure (hp : ∀ t : ℝ, MeasurePreserving P (volume.restrict (Ioc t (t+1))) μ)
    (t : ℝ) {s : Set T} (hs : MeasurableSet s) :
    volume (P ⁻¹' s ∩ Ioc t (t+1)) = μ s := by
  rw [← Measure.restrict_apply' measurableSet_Ioc]
  exact (hp t).measure_preimage hs.nullMeasurableSet

/-- Non-singularity requires no irrationality. A C¹ inverse suffices. -/
theorem nonsingular (F : CircleDeg1Liftˣ)
    (hi : ContDiff ℝ 1 (↑F⁻¹ : CircleDeg1Lift))
    (hp : ∀ t : ℝ, MeasurePreserving P (volume.restrict (Ioc t (t+1))) μ)
    (hg : Measurable g) (hc : Semiconj P (F : CircleDeg1Lift) g) :
    QuasiMeasurePreserving g μ μ := by
  refine ⟨hg.aemeasurable,Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hn
  let f : CircleDeg1Lift := F
  let h : CircleDeg1Lift := ↑F⁻¹
  rw [Measure.map_apply hg hs, ← lift_measure hp 0 (hg hs)]
  apply measure_mono_null _ (null_image hi (show f 0 ≤ f 0 + 1 by linarith)
    (inter_subset_right.trans Ioc_subset_Icc_self) ((lift_measure hp (f 0) hs).trans hn))
  rintro x ⟨hx,hxl,hxr⟩
  refine ⟨f x,⟨?_,(CircleDeg1Lift.toOrderIso F).strictMono hxl,?_⟩,?_⟩
  · change P (f x) ∈ s
    rw [show P (f x) = g (P x) from hc x]
    exact hx
  · rw [← f.map_add_one]
    exact f.monotone hxr
  · change (↑F⁻¹ * ↑F : CircleDeg1Lift) x = x
    simp

/-- A global Lipschitz constant for the logarithmic derivative. -/
theorem log_control (F : CircleDeg1Liftˣ)
    (hf : ContDiff ℝ 2 (F : CircleDeg1Lift))
    (hi : Differentiable ℝ (↑F⁻¹ : CircleDeg1Lift)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |Real.log (deriv (F : CircleDeg1Lift) x) -
      Real.log (deriv (F : CircleDeg1Lift) y)| ≤ L * |x-y| := by
  have hp := positive_derivative F (hf.differentiable (by norm_num)) hi
  have hc : ContDiff ℝ 1 (deriv (F : CircleDeg1Lift)) := ContDiff.deriv' (n := 1) hf
  exact lipschitz_periodic (periodic_log_deriv F) (hc.log (fun x => (hp x).ne'))

variable {f H : CircleDeg1Lift} {x A B L : ℝ} {q : ℕ}

theorem stretch_on_window (hd : Differentiable ℝ f) (hp : ∀ x, 0 < deriv f x)
    (hL : 0 ≤ L) (hl : ∀ x y, |Real.log (deriv f x) - Real.log (deriv f y)| ≤ L * |x-y|)
    (hw : ∑ i ∈ Finset.range q, (f^[i] B - f^[i] A) ≤ 8)
    (hab : A < B) (n : ℕ) (hn : n ≤ q) (c : ℝ) {s : Set ℝ} (hs : s ⊆ Icc A B) :
    volume.real ((fun z => f^[n] z + c) '' s) ≤
      (f^[n] B - f^[n] A) * (Real.exp (8*L) * (volume.real s / (B-A))) := by
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope f^[n] (fun z =>
      Real.exp (∑ i ∈ Finset.range n, Real.log (deriv f (f^[i] z)))) hab
      (hd.continuous.iterate n).continuousOn (fun z _ => iterate_log f hd hp n z)
  let K := Real.exp (8*L) * ((f^[n] B - f^[n] A) / (B-A))
  have hk : 0 < K := by
    unfold K
    rw [← he]
    exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hb (z : ℝ) (hz : z ∈ Icc A B) : ‖deriv (f^[n]) z‖ ≤ K := by
    rw [(iterate_log f hd hp n z).deriv,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    unfold K
    rw [← he,← Real.exp_add, Real.exp_le_exp]
    exact sub_le_iff_le_add.mp (window_distortion hw hab.le hL hl n hn z v hz (Ioo_subset_Icc_self hv))
  have hu : LipschitzOnWith ⟨K,hk.le⟩ (fun z => f^[n] z + c) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [dist_add_right,dist_eq_norm,dist_eq_norm]
    exact (convex_Icc A B).norm_image_sub_le_of_norm_deriv_le (fun z _ =>
      (iterate_log f hd hp n z).differentiableAt) hb (hs hv) (hs hu)
  have hfin : volume s ≠ ∞ :=
    (measure_mono hs).trans_lt isCompact_Icc.measure_lt_top |>.ne
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) (image_length hu)
  rw [ENNReal.toReal_mul] at hm
  refine hm.trans_eq ?_
  change K * volume.real s = _
  unfold K
  ring

end
end ANNS.ChapterIII.Dynamics.Denjoy
