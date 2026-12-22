module

public import ANNS.ChapterIII.PerezOddBounds
public import Mathlib.Analysis.Complex.TaylorSeries

/-! # ANNS III.3.22. Laurent expansion (263) and normalization at infinity

The coefficients are Taylor coefficients of the divided difference of
the regular part. The disk containing K can be closed, as in the notes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Set Metric Filter
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {M : ℝ} {z : ℂ}

/-- The coefficient bₙ of z⁻ⁿ in (263), including the constant term b₀. -/
def laurentCoeff (h : OpenPartialHomeomorph ℂ ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (dslope (regularPart h) 0) 0 / (n.factorial : ℂ)

theorem laurent_zero (h : OpenPartialHomeomorph ℂ ℂ) :
    laurentCoeff h 0 = deriv (regularPart h) 0 := by
  simp [laurentCoeff, dslope_same]

theorem growth_closed (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (hs : K ⊆ closedBall 0 M) :
    0 < ‖regularPart h 0‖ ∧ ‖regularPart h 0‖ ≤ M := by
  have hh' (ε : ℝ) (hε : 0 < ε) :=
    hh.growth hk (hs.trans (closedBall_subset_ball (lt_add_of_pos_right M hε)))
  exact ⟨(hh' 1 zero_lt_one).1,le_of_forall_pos_le_add fun ε hε => (hh' ε hε).2.1⟩

theorem laurent_value (h : OpenPartialHomeomorph ℂ ℂ) (hz : 1 < ‖z‖) :
    dslope (regularPart h) 0 z⁻¹ = h z - z * regularPart h 0 := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans hz)
  rw [dslope_of_ne _ (inv_ne_zero hn), slope_def_field, sub_zero, regularPart_eval h (inv_ne_zero hn),
    inv_inv, div_inv_eq_mul]
  field_simp

theorem laurent_series (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) (hz : 1 < ‖z‖) :
    HasSum (fun n : ℕ => laurentCoeff h n * z⁻¹ ^ n) (h z - z * regularPart h 0) := by
  have hd := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) zero_lt_one)).mpr
    (hh.regularPart_unit hk).1
  have hv : z⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball,dist_zero_right,norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  rw [← laurent_value h hz]
  refine (Complex.hasSum_taylorSeries_on_ball hd hv).congr_fun ?_
  intro n
  simp only [laurentCoeff,sub_zero,smul_eq_mul,div_eq_mul_inv]
  ring

theorem laurent_tail (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) (hz : 1 < ‖z‖) :
    HasSum (fun n : ℕ => laurentCoeff h (n+1) * z⁻¹ ^ (n+1))
      (h z - z * regularPart h 0 - laurentCoeff h 0) := by
  simpa only [Finset.sum_range_one,pow_zero,mul_one] using
    (hasSum_nat_add_iff' 1).mpr (hh.laurent_series hk hz)

/-- Remove the constant term after scaling the leading coefficient to one. -/
theorem normalize_injective {F : ℂ → ℂ} (hc : F 0 ≠ 0)
    (hi : InjOn (fun z : ℂ => z * F z⁻¹) {z : ℂ | 1 < ‖z‖}) :
    InjOn (fun z : ℂ => z + (dslope F 0 z⁻¹ / F 0 - dslope F 0 0 / F 0))
      {z : ℂ | 1 < ‖z‖} := by
  have eq (z : ℂ) (hz : 1 < ‖z‖) :
      z + (dslope F 0 z⁻¹ / F 0 - dslope F 0 0 / F 0) =
        (z * F z⁻¹ - dslope F 0 0) / F 0 := by
    have hn := norm_pos_iff.mp (zero_lt_one.trans hz)
    rw [dslope_of_ne _ (inv_ne_zero hn), slope_def_field, sub_zero, div_inv_eq_mul]
    field_simp
    ring
  intro x hx y hy he
  dsimp only at he
  rw [eq x hx, eq y hy, div_left_inj₀ hc, sub_left_inj] at he
  exact hi hx hy he

theorem regularPart_injective (hh : ExteriorHolomorphic K h) :
    InjOn (fun z : ℂ => z * regularPart h z⁻¹) {z : ℂ | 1 < ‖z‖} := by
  have eq (z : ℂ) (hz : 1 < ‖z‖) : z * regularPart h z⁻¹ = h z := by
    have hn := norm_pos_iff.mp (zero_lt_one.trans hz)
    rw [regularPart_eval h (inv_ne_zero hn), inv_inv, mul_inv_cancel_left₀ hn]
  intro x hx y hy he
  dsimp only at he
  rw [eq x hx, eq y hy] at he
  exact h.injOn (hh.toExterior.source_iff.mpr hx) (hh.toExterior.source_iff.mpr hy) he

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
