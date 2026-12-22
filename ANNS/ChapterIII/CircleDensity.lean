module

public import ANNS.ChapterIII.CircleArcLength
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Real

/-! # Density in inverse images of the shrinking rotation windows

The radius and midpoint in the original coordinate depend on the window.
The differentiation theorem allows these centers to move.
-/

@[expose] public section

open Function Filter Topology MeasureTheory Set Metric
open scoped ENNReal

namespace ANNS.ChapterIII.Dynamics.Denjoy

noncomputable section

private theorem density_intervals {R : Set ℝ} (hR : MeasurableSet R)
    (h : volume R ≠ 0) :
    ∃ x : ℝ, ∀ A B : ℕ → ℝ, (∀ n, A n < x ∧ x < B n) →
      Tendsto A atTop (𝓝 x) → Tendsto B atTop (𝓝 x) →
      Tendsto (fun n => volume.real (Icc (A n) (B n) \ R) / (B n - A n)) atTop (𝓝 0) := by
  have : (ae ((volume : Measure ℝ).restrict R)).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp h)
  have hall := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div.{0,0} (volume : Measure ℝ) R 1
  obtain ⟨x,hx⟩ := hall.exists
  refine ⟨x,?_⟩
  intro A B hAB hA hB
  let w (n : ℕ) := (A n + B n)/2
  let δ (n : ℕ) := (B n - A n)/2
  have hc (n : ℕ) : closedBall (w n) (δ n) = Icc (A n) (B n) := by
    rw [Real.closedBall_eq_Icc]
    unfold w δ
    congr 1 <;> ring
  have hd : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => ?_)⟩
    · simpa only [sub_self,zero_div] using (hB.sub hA).div_const 2
    · exact half_pos (sub_pos.mpr ((hAB n).1.trans (hAB n).2))
  have hmem : ∀ᶠ n in atTop, x ∈ closedBall (w n) (1 * δ n) :=
    Eventually.of_forall (fun n => by
      rw [one_mul,hc]
      exact ⟨(hAB n).1.le,(hAB n).2.le⟩)
  have hh := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (hx w δ hd hmem)
  have ht : Tendsto (fun n =>
      volume.real (Icc (A n) (B n) ∩ R) / (B n - A n)) atTop (𝓝 1) := by
    rw [ENNReal.toReal_one] at hh
    refine hh.congr (fun n => ?_)
    rw [Function.comp_apply,hc,ENNReal.toReal_div,inter_comm]
    change volume.real (Icc (A n) (B n) ∩ R) / volume.real (Icc (A n) (B n)) = _
    rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr ((hAB n).1.trans (hAB n).2).le)]
  have hz := tendsto_const_nhds (x := (1:ℝ)) |>.sub ht
  rw [sub_self] at hz
  refine hz.congr (fun n => ?_)
  have hpos := sub_pos.mpr ((hAB n).1.trans (hAB n).2)
  have hid := measureReal_inter_add_sdiff (μ := volume) (s := Icc (A n) (B n))
    hR isCompact_Icc.measure_lt_top.ne
  rw [Real.volume_real_Icc,max_eq_left hpos.le] at hid
  rw [sub_eq_iff_eq_add,← add_div,add_comm, hid, div_self hpos.ne']

/-- At some density point, the complements of the lifted windows have
vanishing proportion in the source coordinate, even for a singular conjugacy. -/
theorem shrinking_windows {R : Set ℝ} (hR : MeasurableSet R) (h : volume R ≠ 0)
    (H : CircleDeg1Liftˣ) {q : ℕ → ℕ} (hq : ∀ n, 0 < q n) (ht : Tendsto q atTop atTop) :
    ∃ x : ℝ, ∃ A B : ℕ → ℝ, (∀ n, Window H (q n) x (A n) (B n)) ∧
      Tendsto (fun n => volume.real (Icc (A n) (B n) \ R) / (B n - A n)) atTop (𝓝 0) := by
  obtain ⟨x,hx⟩ := density_intervals hR h
  let e := CircleDeg1Lift.toOrderIso H
  let δ (n : ℕ) := 2 * (1 / (q n : ℝ))
  let A (n : ℕ) := e.symm (e x - δ n)
  let B (n : ℕ) := e.symm (e x + δ n)
  have hw (n : ℕ) : Window H (q n) x (A n) (B n) := by
    have hqn : (q n:ℝ) ≠ 0 := by exact_mod_cast (hq n).ne'
    refine ⟨hq n, ?_, ?_⟩
    · change (q n : ℝ) * (e (e.symm (e x - δ n)) - e x) = -2
      rw [e.apply_symm_apply]
      unfold δ
      field_simp
      ring
    · change (q n : ℝ) * (e (e.symm (e x + δ n)) - e x) = 2
      rw [e.apply_symm_apply]
      unfold δ
      field_simp
      ring
  have hd : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, Function.comp_apply, mul_zero] using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht).const_mul 2
  refine ⟨x,A,B,hw,hx A B (fun n => (hw n).ordered) ?_ ?_⟩
  · have hA := e.symm.continuous.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := e x)).sub hd)
    simpa only [A, Function.comp_def, sub_zero,OrderIso.symm_apply_apply] using hA
  · have hB := e.symm.continuous.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := e x)).add hd)
    simpa only [B, Function.comp_def, add_zero,OrderIso.symm_apply_apply] using hB

end
end ANNS.ChapterIII.Dynamics.Denjoy
