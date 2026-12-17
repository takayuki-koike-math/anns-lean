module

public import ANNS.ChapterIII.HartogsInduction

/-! # ANNS III.1.18. Joint analyticity in the bounded case -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.Hartogs

open Filter Set Metric
open scoped Topology NNReal Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {U : Set E} {f : E → ℂ → ℂ} {r R M : ℝ}

def summand (f : E → ℂ → ℂ) (k : ℕ) (p : E × ℂ) := coeff (f p.1) k * p.2^k

omit [FiniteDimensional ℂ E] [NormedSpace ℂ E] [NormedAddCommGroup E] in
theorem bounded_uniform (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R)
    (hv : ∀ z ∈ U, DifferentiableOn ℂ (f z) (ball 0 R))
    (hb : ∀ z ∈ U, ∀ w ∈ ball (0 : ℂ) R, ‖f z w‖ ≤ M) :
    TendstoUniformlyOn (fun N : ℕ ↦ fun p ↦ ∑ k ∈ Finset.range N, summand f k p)
      (Function.uncurry f) atTop (U ×ˢ ball 0 r) := by
  have hs := (summable_geometric_of_lt_one (div_nonneg hr hR.le)
    ((div_lt_one hR).mpr hrR)).mul_left M
  have h (k) (p : E × ℂ) (hp : p ∈ U ×ˢ ball 0 r) :
      ‖summand f k p‖ ≤ M * (r / R)^k := by
    rw [summand,norm_mul,norm_pow,div_pow,← mul_div_assoc,mul_div_right_comm]
    exact mul_le_mul (formula_109 hR (hv _ hp.1) (hb _ hp.1) k)
      (pow_le_pow_left₀ (norm_nonneg _) (show ‖p.2‖ ≤ r by
        exact le_of_lt (by simpa [mem_ball] using hp.2)) _)
      (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (formula_109 hR (hv _ hp.1) (hb _ hp.1) k))
  intro V hV
  filter_upwards [tendsto_finset_range.eventually (tendstoUniformlyOn_tsum hs h V hV)]
    with N hN p hp
  have hw : ‖p.2‖ < R := lt_trans (show ‖p.2‖ < r by simpa [mem_ball] using hp.2) hrR
  have he : (∑' k, summand f k p) = Function.uncurry f p := (coeff_hasSum (hv _ hp.1) hw).tsum_eq
  rw [← he]
  exact hN p hp

theorem bounded_smaller (hU : IsOpen U) (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R)
    (hh : ∀ w ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (fun z ↦ f z w) U)
    (hv : ∀ z ∈ U, DifferentiableOn ℂ (f z) (ball 0 R))
    (hb : ∀ z ∈ U, ∀ w ∈ ball (0 : ℂ) R, ‖f z w‖ ≤ M) :
    AnalyticOnNhd ℂ (Function.uncurry f) (U ×ˢ ball 0 r) := by
  let _ := FiniteDimensional.proper ℂ E
  have hd (N : ℕ) : DifferentiableOn ℂ (fun p ↦ ∑ k ∈ Finset.range N, summand f k p)
      (U ×ˢ ball 0 r) := by
    refine DifferentiableOn.fun_sum (A := summand f) fun k _ ↦ ?_
    have hm : MapsTo Prod.fst (U ×ˢ ball (0 : ℂ) r) U := fun _ hp ↦ hp.1
    exact ((mini_exercise_1_21 hU hR hh hv hb k).comp differentiableOn_fst hm).mul
      (differentiableOn_snd.pow k)
  have hm := (Oka.Preparation.holomorphic_locally_uniform_limit_fderiv
    (hU.prod isOpen_ball) hd (bounded_uniform hR hr hrR hv hb).tendstoLocallyUniformlyOn).1
  exact Oka.Cauchy.analyticOnNhd_of_differentiableOn (hU.prod isOpen_ball) hm

theorem bounded_case (hU : IsOpen U) (hR : 0 < R)
    (hh : ∀ w ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (fun z ↦ f z w) U)
    (hv : ∀ z ∈ U, DifferentiableOn ℂ (f z) (ball 0 R))
    (hb : ∀ z ∈ U, ∀ w ∈ ball (0 : ℂ) R, ‖f z w‖ ≤ M) :
    AnalyticOnNhd ℂ (Function.uncurry f) (U ×ˢ ball 0 R) := by
  intro p hp
  obtain ⟨r,hr,hrR⟩ := exists_between (show ‖p.2‖ < R by simpa [mem_ball] using hp.2)
  exact bounded_smaller hU hR ((norm_nonneg _).trans hr.le) hrR hh hv hb p
    ⟨hp.1,by simpa [mem_ball] using hr⟩

end ANNS.ChapterIII.Hartogs
