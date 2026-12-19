module

public import ANNS.ChapterIII.FriedrichsSystem
public import ANNS.ChapterIII.FriedrichsMoment

/-! # ANNS III.2.107. A domain estimate for first-order systems with variable coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory LineDeriv
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
namespace ANNS.ChapterIII.Friedrichs
open L2Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K : E → ℝ} {ε : ℝ}


variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
    {d : D → E} {a : D → J → I → Factor E}
    {u y : I → Lp ℂ 2 μ} {w v : J → Lp ℂ 2 μ}


theorem System.uniform (h : System d a u v w y)
    (hK : ContDiff ℝ 1 K) (hs : HasCompactSupport K) {ε : ℝ} (he : ε ≠ 0) :
    ‖(∑ j, avg K ε (v j) (w j)) - ∑ i,avg K ε (u i) (y i)‖ ≤
      ∑ k, ∑ j, ∑ i, moment μ (dk K (d k)) * ((a k j i).lip : ℝ) * ‖u i‖ * ‖w j‖ := by
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr he))).mp
  rw [← norm_mul,h.identity hK hs,Complex.norm_real]
  simp_rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ ↦ ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ ↦ ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
  exact (a k j i).commute_avg (dk_continuous hK (d k)) (dk_support hs (d k)) ε (u i) (w j)

/-- A local Green inequality. Lower order terms can be included in v and y.
The right hand side tends to zero as u tends to zero in L² for fixed w. -/
theorem System.bound (h : System d a u v w y)
    (hK : ContDiff ℝ 1 K) (hs : HasCompactSupport K) (hn : ∫ t,K t ∂μ = 1) :
    ‖(∑ j, ⟪v j,w j⟫_ℂ) - ∑ i,⟪u i,y i⟫_ℂ‖ ≤
      ∑ k, ∑ j, ∑ i, moment μ (dk K (d k)) * ((a k j i).lip : ℝ) * ‖u i‖ * ‖w j‖ := by
  have hg := tendsto_finsetSum Finset.univ (fun j _ ↦ avg_limit hK.continuous hs hn (v j) (w j))
  have hf := tendsto_finsetSum Finset.univ (fun i _ ↦ avg_limit hK.continuous hs hn (u i) (y i))
  refine le_of_tendsto (((hg.sub hf).norm).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact h.uniform hK hs he

end ANNS.ChapterIII.Friedrichs
