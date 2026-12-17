module

public import ANNS.ChapterIII.HartogsDirections
public import ANNS.ChapterIII.HartogsInduction

/-! # ANNS III.1.18. From a common small radius to a large radius in every direction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.Hartogs

open Filter Set Metric
open scoped Topology NNReal Classical

variable {T : Type} [Nonempty T] {f : T → ℂ → ℂ → ℂ} {δ r R ρ M : ℝ}

/-- Separate analyticity on the small cylinder and pointwise bounds on larger
discs yield a uniform bound at each common interior point of those larger discs. -/
theorem enlarge (hδ : 0 < δ) (hδR : δ ≤ R) (hρ : ρ < r)
    (hh : ∀ v w, w ∈ ball (0 : ℂ) δ → DifferentiableOn ℂ (fun z ↦ f v z w) (ball 0 r))
    (hv : ∀ v, ∀ z ∈ ball (0 : ℂ) r, DifferentiableOn ℂ (f v z) (ball 0 R))
    (hb : ∀ v, ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) δ, ‖f v z w‖ ≤ M)
    (hp : ∀ z ∈ ball (0 : ℂ) r, ∃ C : ℝ, ∀ v, ∀ w ∈ ball (0 : ℂ) R, ‖f v z w‖ ≤ C)
    {t : ℂ} (ht : ‖t‖ < R) :
    ∃ C : ℝ, ∀ v, ∀ z ∈ ball (0:ℂ) ρ, ‖f v z t‖ ≤ C := by
  have hR := hδ.trans_le hδR
  let b (v : T) (n : ℕ) (z : ℂ) := coeff (f v z) n
  have hs (v : T) (z : ℂ) (hz : z ∈ ball 0 r) :
      DifferentiableOn ℂ (f v z) (ball 0 δ) :=
    (hv v z hz).mono (ball_subset_ball hδR)
  have hd (v) (n) : DifferentiableOn ℂ (b v n) (ball 0 r) :=
    mini_exercise_1_21 isOpen_ball hδ (hh v) (hs v) (hb v) n
  have hsmall (v) (n) (z) (hz : z ∈ ball 0 r) : ‖b v n z‖ ≤ M * (δ⁻¹)^n := by
    rw [inv_pow,← div_eq_mul_inv]
    exact formula_109 hδ (hs v z hz) (hb v z hz) n
  have hbig (z) (hz : z ∈ ball (0:ℂ) r) : ∃ C : ℝ, ∀ v n, ‖b v n z‖ ≤ C * (R⁻¹)^n := by
    obtain ⟨C,hC⟩ := hp z hz
    refine ⟨C,fun v n ↦ ?_⟩
    rw [inv_pow,← div_eq_mul_inv]
    exact formula_109 hR (hv v z hz) (hC v) n
  obtain ⟨s,hs₀,hsR⟩ := exists_between ht
  have hspos := (norm_nonneg t).trans_lt hs₀
  have ht' : s⁻¹ * ‖t‖ < 1 := (inv_mul_lt_iff₀ hspos).mpr (by rwa [mul_one])
  obtain ⟨C,hC⟩ := uniform_series_bound hρ (inv_pos.mpr hδ) (inv_nonneg.mpr hR.le)
    (by simpa only [one_div] using one_div_lt_one_div_of_lt hspos hsR) hd hsmall hbig ht'
  exact ⟨C,fun v z hz ↦ hC v z hz _ (coeff_hasSum (hv v z (ball_subset_ball hρ.le hz)) ht)⟩

end ANNS.ChapterIII.Hartogs
