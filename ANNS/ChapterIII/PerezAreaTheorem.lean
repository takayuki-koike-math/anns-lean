module

public import ANNS.ChapterIII.PerezAreaLimit
public import ANNS.ChapterIII.PerezEnclosure
public import ANNS.ChapterIII.PerezBessel
public import ANNS.ChapterIII.PerezPolar
public import ANNS.ChapterIII.PerezOddTail

/-! # III.3.22. Grönwall's area theorem and the estimates in (264)

On a closed annulus we integrate the finite Bessel lower bounds. An
area-preserving correction up to order R⁻⁴ cancels the leading error on
the outer circle. Subtract πR² before sending R to infinity. The inner
circle then decreases to radius one while the sum is still finite.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
open Set Filter Metric MeasureTheory Function
open scoped Topology Real ComplexConjugate

namespace ANNS.ChapterIII.Dynamics.Perez.Area

/-- Normalized Grönwall inequality, for every finite section of the series. -/
theorem finite_area (B : ℂ → ℂ) (hB : DifferentiableOn ℂ B (ball 0 1))
    (hi : InjOn (fun z : ℂ => z + (B z⁻¹ - B 0)) {z : ℂ | 1 < ‖z‖}) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      ‖iteratedDeriv n (deriv B) 0 / (n.factorial : ℂ)‖ ^ 2 / ((n : ℝ) + 1)) ≤ 1 := by
  let a := fun n : ℕ => ‖iteratedDeriv n (deriv B) 0 / (n.factorial : ℂ)‖ ^ 2
  let f := fun z : ℂ => z + (B z⁻¹ - B 0)
  have hd : DifferentiableOn ℂ f {z : ℂ | 1 < ‖z‖} :=
    fun _ hz => (center_diff hB hz).differentiableWithinAt
  have ho : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  apply inner_limit a N
  intro ρ hρ
  obtain ⟨E,hE,he⟩ := center_enclosure hB hρ
  apply annular_limit (b := ‖deriv B 0‖) (E := E)
  filter_upwards [he,eventually_gt_atTop ρ,eventually_ge_atTop ‖deriv B 0‖] with R hball hR hbR
  have Rp := (zero_lt_one.trans hρ).trans hR
  let s := {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hs : MeasurableSet s :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hs' : s ⊆ {z : ℂ | 1 < ‖z‖} := fun _ hz => hρ.trans_le hz.1
  have hl := polar_lower_bound (fun z => ‖deriv f z‖ ^ 2) a N hρ hR
    (((hd.deriv ho).continuousOn.norm.pow 2).mono hs')
    (fun _ hr => Bessel.circle_lower hB (hρ.trans_le hr.1) N)
  have low : π * (R^2 + (weightedSum a N ρ - weightedSum a N R - ρ^2)) ≤
      volume.real (f '' s) := by
    rw [conformal_area hs (fun z hz => hd.differentiableAt (ho.mem_nhds (hs' hz)))
      (hi.mono hs')]
    simp only [weightedSum, mul_sub, Finset.sum_sub_distrib] at hl ⊢
    linarith only [hl]
  let b := deriv B 0 / (R:ℂ)^2
  have hb : ‖b‖ = ‖deriv B 0‖ / R^2 := by
    unfold b
    rw [norm_div,norm_pow,Complex.norm_real, Real.norm_eq_abs,abs_of_pos Rp]
  have sub : shear b '' (f '' s) ⊆ closedBall (0:ℂ) (R + E/R^2) := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact hball z hz.1 hz.2
  have hu := measureReal_mono (μ:=volume) sub (isCompact_closedBall (0:ℂ) (R + E/R^2)).measure_ne_top
  rw [shear_image, hb, disk_area (by positivity)] at hu
  have hdet : 0 ≤ 1 - (‖deriv B 0‖ / R^2)^2 := by
    have hbnd : ‖deriv B 0‖ / R^2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact hbR.trans (by nlinarith [hρ.trans hR])
    nlinarith [show 0 ≤ ‖deriv B 0‖ / R^2 by positivity]
  rw [abs_of_nonneg hdet] at hu
  have hc := (mul_le_mul_of_nonneg_left low hdet).trans hu
  apply le_of_mul_le_mul_left _ Real.pi_pos
  rw [← mul_assoc, mul_comm π, mul_assoc]
  exact hc

end ANNS.ChapterIII.Dynamics.Perez.Area

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

/-- ANNS III.3.22, equation (264). The leading coefficient is taken in modulus,
so the estimate also applies before choosing the rotation at infinity. -/
theorem lemma_3_22 {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {M c : ℝ}
    (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (hs : K ⊆ closedBall 0 M) (hc : ‖regularPart h 0‖ = c) :
    Metric.diam K / 4 ≤ c ∧ c ≤ M ∧ ‖laurentCoeff h 0‖ ≤ 2 * c ∧
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖laurentCoeff h (n+1)‖ ^ 2) ∧
    (∑' n : ℕ, ((n : ℝ) + 1) * ‖laurentCoeff h (n+1)‖ ^ 2) ≤ c ^ 2 :=
  hh.lemma_3_22_of_area hk hs hc Area.finite_area

/-- The Laurent remainder bound at the beginning of the proof of III.3.23.
No coefficient inequality is required as a separate input. -/
theorem laurent_remainder {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {M : ℝ} {z : ℂ}
    (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (hs : K ⊆ closedBall 0 M) (hz : 1 < ‖z‖) :
    ‖h z - z * regularPart h 0 - laurentCoeff h 0‖ ≤
      M * Real.sqrt (-Real.log (1 - (‖z‖⁻¹) ^ 2)) := by
  obtain ⟨_,_,_,hu,hv⟩ := hh.lemma_3_22 hk hs rfl
  exact hh.laurent_tail_bound hk hs hz hu hv

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
