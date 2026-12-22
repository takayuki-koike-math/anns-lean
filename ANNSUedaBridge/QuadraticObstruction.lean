module

public import ANNSUedaBridge.QuadraticBound

/-! # ANNS III.3.12,14. An unconditional obstruction using one point on a periodic orbit. -/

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

open SmallCycles Polynomial

variable {θ : ℝ} {μ : ℂ} {d : ℕ} {P : ℂ[X]}

/-- A stronger obstruction when only non-linearizability is required: the
whole cycle need not stay small in order to contradict the invariant disc. -/
theorem positive_bound_of_linearizing (u : Normalized P d μ)
    (hu : ‖μ‖ = 1) (hm : Aperiodic μ) {g : ℂ → ℂ}
    (v : Linearizing (value P) μ g) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, 0 < n → r ≤ bound d μ n := by
  obtain ⟨G,e,_⟩ := u.germ hu
  have ha : AnalyticAt ℂ (value P) 0 := by rw [← e];exact G.regular _ G.zero
  obtain ⟨_,_,_,D,h⟩ := rotation_model ha hu v (ball_mem_nhds 0 (by norm_num : (0:ℝ) < 2))
  obtain ⟨r,p,w⟩ := D.cleared_ball hm h
  refine ⟨r,p,fun n hn => ?_⟩
  obtain ⟨z,hz,hb,hp⟩ := u.formula_257 hm hn
  exact le_of_not_gt fun y => hz ((w z (mem_ball_zero_iff.mpr (hb.trans_lt y))).2 n hn hp.eq)

namespace Quadratic

theorem as_polynomial (θ : ℝ) :
    family θ = value ((X:ℂ[X])^2 + C (rot θ) * X) := by
  ext z
  simp [family,value,add_comm]

theorem Linearizable.positive_bound (l : Linearizable θ) (h : Irrational θ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, 0 < n → r ≤ bound 2 (rot θ) n := by
  obtain ⟨_,w⟩ := l
  rw [as_polynomial] at w
  exact positive_bound_of_linearizing (monomial_normalized _ le_rfl)
    (rot_norm θ) ((irrational_iff θ).mpr h) w

theorem obstruction (h : Irrational θ)
    (t : ∀ r : ℝ, 0 < r → ∃ n : ℕ, 0 < n ∧ bound 2 (rot θ) n < r) :
    ¬ Linearizable θ ∧ ¬ IsBrjuno θ := by
  have u : ¬ Linearizable θ := by
    intro l
    obtain ⟨_,p,w⟩ := l.positive_bound h
    obtain ⟨n,hn,b⟩ := t _ p
    exact b.not_ge (w n hn)
  exact ⟨u,fun b => u (of_brjuno h b)⟩

end Quadratic
end
end ANNS.ChapterIII.Dynamics
