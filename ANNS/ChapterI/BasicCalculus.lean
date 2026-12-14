module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

/-! # Elementary calculus: ANNS I.4.1–I.4.3

The separate-smoothness counterexample follows Appendix p. 801. Lean's total
division already assigns zero at the origin, so no separate branch is needed.
The power-integrability criterion reuses mathlib's proof of the improper
endpoint criterion; the corresponding integral value is also exported.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace ANNS.BasicCalculus

/-- The function in Mini-Exercise I.4.1, with its prescribed value at the origin. -/
noncomputable def separatelySmooth (p : ℝ × ℝ) : ℝ := p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

@[simp] theorem separatelySmooth_origin : separatelySmooth (0, 0) = 0 := by
  simp [separatelySmooth]

theorem separatelySmooth_left (y : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ => separatelySmooth (x, y)) := by
  by_cases hy : y = 0
  · subst y
    simpa [separatelySmooth] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)))
  · change ContDiff ℝ ∞ (fun x : ℝ => x * y / (x ^ 2 + y ^ 2))
    exact (contDiff_id.mul contDiff_const).div
      ((contDiff_id.pow 2).add contDiff_const)
      (fun x => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)))

theorem separatelySmooth_right (x : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ => separatelySmooth (x, y)) := by
  have heq : (fun y : ℝ => separatelySmooth (x, y)) =
      (fun y : ℝ => separatelySmooth (y, x)) := by
    funext y
    simp [separatelySmooth, mul_comm, add_comm]
  rw [heq]
  exact separatelySmooth_left x

theorem separatelySmooth_diagonal {t : ℝ} (ht : t ≠ 0) :
    separatelySmooth (t, t) = 1 / 2 := by
  dsimp [separatelySmooth]
  have hd : t ^ 2 + t ^ 2 ≠ 0 := ne_of_gt (add_pos (sq_pos_of_ne_zero ht) (sq_pos_of_ne_zero ht))
  field_simp [hd]
  ring

theorem separatelySmooth_not_continuousAt :
    ¬ ContinuousAt separatelySmooth (0, 0) := by
  intro h
  have hc : ContinuousAt (fun t : ℝ => separatelySmooth (t, t)) 0 :=
    ContinuousAt.comp (f := fun t : ℝ => (t, t)) (x := 0) h
      (continuous_id.prodMk continuous_id).continuousAt
  have hzero : Tendsto (fun t : ℝ => separatelySmooth (t, t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hhalf : Tendsto (fun t : ℝ => separatelySmooth (t, t)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (separatelySmooth_diagonal (ne_of_gt ht)).symm
  have := tendsto_nhds_unique hzero hhalf
  norm_num at this

end ANNS.BasicCalculus

namespace ANNS.ChapterI

/-- ANNS Mini-Exercise I.4.1, all three assertions for the prescribed function. -/
theorem mini_exercise_4_1 :
    (∀ y : ℝ, ContDiff ℝ ∞ (fun x : ℝ => BasicCalculus.separatelySmooth (x, y))) ∧
    (∀ x : ℝ, ContDiff ℝ ∞ (fun y : ℝ => BasicCalculus.separatelySmooth (x, y))) ∧
    ¬ ContinuousAt BasicCalculus.separatelySmooth (0, 0) :=
  ⟨BasicCalculus.separatelySmooth_left, BasicCalculus.separatelySmooth_right,
    BasicCalculus.separatelySmooth_not_continuousAt⟩

/-- ANNS Lemma I.4.2: endpoint integrability of the nonnegative real power. -/
theorem lemma_4_2 {ε a : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ => t ^ a) (Ioo 0 ε) ↔ -1 < a :=
  intervalIntegral.integrableOn_Ioo_rpow_iff hε

/-- ANNS Mini-Exercise I.4.3 asks for the proof of Lemma I.4.2. -/
theorem mini_exercise_4_3 {ε a : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ => t ^ a) (Ioo 0 ε) ↔ -1 < a := lemma_4_2 hε

/-- The value in the convergent case, as computed in Appendix p. 802. -/
theorem mini_exercise_4_3_integral {ε a : ℝ} (ha : -1 < a) :
    (∫ t in (0 : ℝ)..ε, t ^ a) = ε ^ (a + 1) / (a + 1) := by
  rw [integral_rpow (Or.inl ha), Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]

end ANNS.ChapterI
