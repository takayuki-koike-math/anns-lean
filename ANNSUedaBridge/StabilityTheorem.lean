module

public import ANNSUedaBridge.StabilityRotation

/-! # ANNS III.3.11. A uniform radius theorem for small perturbations of rotations. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Stability
open SiegelMajorant Brjuno
variable {e : ℕ → ℝ} {K : ℝ} {i j k n N : ℕ}

open Schroeder
variable {r t s ε δ : ℝ} {b a : ℕ → ℂ} {f g : ℂ → ℂ} {μ : ℂ} {p : Series}

theorem choices (hr' : r < 1) :
    ∃ K ε s : ℝ, 1 ≤ K ∧ 0 < ε ∧ s < 1 ∧ loss K * r + ε * (1 / (1-s)) ≤ s := by
  have a : Tendsto loss atTop (𝓝 1) := by
    have b : Tendsto (fun k : ℝ => 8 * Real.log 4 / k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have p := b.rexp
    rw [Real.exp_zero] at p
    exact p
  have v : Tendsto (fun k => loss k * r) atTop (𝓝 r) := by simpa using a.mul_const r
  obtain ⟨K,hK,w⟩ := ((eventually_ge_atTop (1:ℝ)).and (v.eventually (gt_mem_nhds hr'))).exists
  obtain ⟨s,i,j⟩ := exists_between (show loss K * r < 1 from w)
  refine ⟨K,(s-loss K * r)*(1-s),s,hK,mul_pos (sub_pos.mpr i) (sub_pos.mpr j),j,?_⟩
  apply le_of_eq
  rw [mul_assoc,mul_one_div,div_self (sub_pos.mpr j).ne',mul_one]
  ring

/-- For any prescribed loss of radius, the required ratio between the
arithmetic constant and the nonlinear coefficient bound is uniform. -/
theorem uniform (hr : 0 < r) (hr' : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (μ : ℂ) (f : ℂ → ℂ) (p : Series),
      0 < δ → ‖μ‖ = 1 → HasFPowerSeriesAt f p 0 → f 0 = 0 → deriv f 0 = μ →
      (∀ j, 2 ≤ j → ‖p.coeff j‖ ≤ δ) →
      (∀ j : ℕ, 0 < j → C * δ ≤ gap μ j * (j:ℝ)^2) →
      ∃ g, Linearizing f μ g ∧ AnalyticOnNhd ℂ g (ball 0 r) ∧
        MapsTo g (ball 0 r) (ball 0 1) := by
  obtain ⟨K,ε,s,hK,he,hs,w⟩ := choices hr'
  have hk := zero_lt_one.trans_le hK
  refine ⟨K^2 / ε,by positivity,?_⟩
  intro δ μ f p hd hu hf hz hm u v
  have h := spaced_gap hu hd he hK v
  have g : Nonresonant μ := by
    refine ⟨norm_ne_zero_iff.mp (by rw [hu];norm_num),?_⟩
    intro j hj a
    have z := h.divisor hj
    simp [scaledGap,gap,a] at z
  have e := recursion p.coeff g
  obtain ⟨a,b⟩ := h.sums (fun j => norm_nonneg (coefficients p.coeff μ j))
    (by rw [e.zero,norm_zero]) (by rw [e.one,norm_one]) hr.le he.le hs w
    (recurrence hu hd he u e)
  obtain ⟨k,t,i,j⟩ := from_recursion hf hz hm hr e a b
  exact ⟨k,t,i,fun z h => mem_ball_zero_iff.mpr ((j z h).trans_lt hs)⟩

end Stability
end
end ANNS.ChapterIII.Dynamics
