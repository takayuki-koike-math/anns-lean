module

public import ANNS.ChapterIII.PerezJordanLog
public import ANNS.ChapterI.RouchePerturbation
public import Mathlib.Topology.Piecewise

/-! # ANNS III.3.19. The index of a bounded complementary domain -/

@[expose] public section
noncomputable section

open Function Filter Set Metric Complex
open scoped Topology
open ANNS.RootContinuity.Rouche

namespace ANNS.ChapterIII.Dynamics.Perez.Jordan

variable {U : Set ℂ} {x y : ℂ} {a b : ℤ}

/-- A nonzero power of z-x has no continuous logarithm on any large circle. -/
theorem outer_index (hb : Bornology.IsBounded U) (hx : x ∈ U)
    {L : ℂ → ℂ} (hl : Continuous L) (he : ∀ z ∉ U, exp (L z) = (z-x)^a) :
    a = 0 := by
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_ball x).mp hb
  have hp : 0 < r := by simpa using hr hx
  have hn : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  let p (t : ℝ) := x + (r : ℂ) * phase t
  have ho (t) : p t ∉ U := by
    intro h
    have ha := hr h
    unfold p at ha
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      phase_norm, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hp] at ha
    exact lt_irrefl _ ha
  let F (t : ℝ) := L (p t) - a * (log r + turn t)
  have hc : Continuous F := by
    have h := phase_continuous
    unfold F p turn
    fun_prop
  have heq (t : ℝ) : exp (F t) = 1 := by
    unfold F
    rw [exp_sub, he _ (ho t), exp_intCast_mul, exp_add, exp_log hn]
    unfold p
    rw [add_sub_cancel_left]
    exact div_self (zpow_ne_zero a (mul_ne_zero hn (exp_ne_zero (turn t))))
  have ha := constant_logarithm hc heq 1 0
  simp only [F,p,phase_period,turn,ofReal_one,ofReal_zero,zero_mul,one_mul,add_zero] at ha
  have he' : (a : ℂ) * period = 0 := by linear_combination -ha
  have hne : period ≠ 0 := by
    unfold period
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  exact_mod_cast (mul_eq_zero.mp he').resolve_right hne

/-- A logarithmic relation between the factors centered at an interior and
an exterior point has zero coefficient at the interior point. -/
theorem inner_index (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hx : x ∈ U) (hy : y ∉ closure U) {H : ℂ → ℂ} (hc : Continuous H)
    (he : ∀ z ∈ frontier U, exp (H z) = (z-x)^a * (z-y)^b) : a = 0 := by
  classical
  have ht (z : ℂ) (hz : z ∈ closure U) : z - y ≠ 0 :=
    sub_ne_zero.mpr (fun e => hy (e ▸ hz))
  have hs (z : ℂ) (hz : z ∈ closure Uᶜ) : z - x ≠ 0 := by
    rw [ho.isClosed_compl.closure_eq] at hz
    exact sub_ne_zero.mpr (fun e => hz (e.symm ▸ hx))
  let W := U.piecewise (fun z : ℂ => (z-y)^b) (fun z : ℂ => exp (H z) / (z-x)^a)
  have hw : Continuous W := by
    apply continuous_piecewise
    · intro z hz
      have hzx : z-x ≠ 0 := hs z (by rw [frontier_eq_closure_inter_closure] at hz; exact hz.2)
      rw [he z hz, mul_comm, mul_div_cancel_right₀ _ (zpow_ne_zero a hzx)]
    · exact (continuous_id.sub continuous_const).continuousOn.zpow₀ b
        (fun z hz => Or.inl (ht z hz))
    · exact (continuous_exp.comp hc).continuousOn.div
        ((continuous_id.sub continuous_const).continuousOn.zpow₀ a
          (fun z hz => Or.inl (hs z hz)))
        (fun z hz => zpow_ne_zero a (hs z hz))
  have hn (z) : W z ≠ 0 := by
    by_cases h : z ∈ U
    · simp only [W, piecewise, ite_eq_left h]
      exact zpow_ne_zero b (ht z (subset_closure h))
    simp only [W, piecewise, ite_eq_right h]
    exact div_ne_zero (exp_ne_zero _) (zpow_ne_zero a (hs z (subset_closure h)))
  obtain ⟨g,hg,hg'⟩ := log_lift x hw hn
  refine outer_index hb hx (hc.sub hg) (fun z hz => ?_)
  simp only [Pi.sub_apply, exp_sub,hg',W,piecewise,ite_eq_right hz,div_div_cancel₀ (exp_ne_zero _)]

end ANNS.ChapterIII.Dynamics.Perez.Jordan
