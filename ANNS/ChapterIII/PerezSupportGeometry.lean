module

public import ANNS.ChapterIII.PerezExteriorComposition

/-! # ANNS III.3.29. A geometric obstruction for the support argument -/

@[expose] public section
noncomputable section
open Set Metric
open scoped ComplexConjugate

namespace ANNS.ChapterIII.Dynamics.Perez

theorem collar_distortion {u v : ℂ} (hu : 1 < ‖u‖) (hu' : ‖u‖ - 1 < 1)
    (hv : ‖u‖ - 1 < (‖v‖ - 1)/4) :
    ‖1 - conj u * v‖ ≤ 3 * ‖v-u‖ := by
  have h₁ : 3 * (‖u‖ - 1) ≤ ‖v-u‖ := by linarith [norm_sub_norm_le v u]
  have h₂ : ‖1 - conj u * u‖ ≤ ‖v-u‖ := by
    rw [mul_comm (conj u),Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by nlinarith : 1 - ‖u‖^2 ≤ 0)]
    nlinarith
  have he : 1 - conj u * v = (1 - conj u * u) - conj u * (v-u) := by ring
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_conj]
  nlinarith [norm_nonneg (v-u)]

/-- No open ball around a boundary point can admit this uniform Blaschke
estimate. The implication from a missing ball of the support to the estimate
is the separate analytic step. -/
theorem no_uniform_gap {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
    (hh : Exterior K h) (hk : IsCompact K) {x : ℂ} (hx : x ∈ frontier K)
    {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ u v : ℂ, 1 < ‖u‖ → 1 < ‖v‖ → u ≠ v → dist x (h u) < δ →
      δ * ‖v-u‖ ≤ ‖1 - conj u * v‖ * ‖h v - h u‖) : False := by
  rw [frontier_eq_closure_inter_closure,hk.isClosed.closure_eq] at hx
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hx.2 (δ/8) (by positivity)
  let v := h.symm z
  have hv : 1 < ‖v‖ := hh.inverse_outside hz
  have hv' : h v = z := h.right_inv (by rw [hh.target];exact hz)
  obtain ⟨β,hβ,ht⟩ := hh.lemma_3_21_ii hk ⟨x,hx.1⟩
    (lt_min zero_lt_one (show 0 < (‖v‖ - 1)/4 by linarith))
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx.2 (min β (δ/8)) (by positivity)
  let u := h.symm y
  have hu' : h u = y := h.right_inv (by rw [hh.target];exact hy)
  have hi : infDist y K < β :=
    (infDist_le_dist_of_mem hx.1).trans_lt (by rw [dist_comm];exact (lt_min_iff.mp hy').1)
  obtain ⟨hu,hu₁⟩ := ht _ hy hi
  obtain ⟨hu₂,hu₃⟩ := lt_min_iff.mp hu₁
  have huv : ‖u‖ < ‖v‖ := by
    change ‖u‖ - 1 < (‖v‖ - 1)/4 at hu₃
    linarith
  have hne : u ≠ v := fun e => huv.ne (congrArg norm e)
  have hmin := (lt_min_iff.mp hy').2
  have hdist : ‖h v - h u‖ < δ/4 := by
    rw [hv',hu',← dist_eq_norm]
    linarith [dist_triangle z x y,dist_comm x z]
  have hlim := he u v hu hv hne (by rw [hu'];linarith)
  have hw : 0 < ‖v-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have ha := hlim.trans (mul_le_mul_of_nonneg_right
    (collar_distortion hu hu₂ hu₃) (norm_nonneg (h v - h u)))
  nlinarith [mul_lt_mul_of_pos_left hdist hw,mul_pos hδ hw]

end ANNS.ChapterIII.Dynamics.Perez
