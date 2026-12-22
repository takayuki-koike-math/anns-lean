module

public import ANNSUedaBridge.NewtonRotation

/-! # ANNS III.3.13(i). Quadratic reduction of the nonlinear error. -/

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
namespace Newton
open Schroeder SmallCycles
variable {μ z w : ℂ} {f u T : ℂ → ℂ} {r s d ε M C : ℝ} {n N : ℕ}

theorem Rotation.maps (b : Rotation μ f r ε) (h : ‖μ‖ = 1)
    (hz : z ∈ closedBall 0 r) : ‖f z‖ ≤ ‖z‖ + ε := by
  have t := norm_le_norm_sub_add (f z) (μ*z)
  rw [norm_mul,h,one_mul] at t
  linarith [b.size z hz]

theorem Near.reduction (a : Near u s d M) (hs : 2*d < s)
    (h : ‖μ‖ = 1) (b : Rotation μ f r ε) (hr : s ≤ r) (he : ε ≤ d)
    (c : Correction μ (residual μ f) u (s+d) M) :
    Rotation μ (moved f u s) (s-2*d) (M/d*ε) := by
  have p : 0 < s := by linarith [a.pos]
  have l := a.preserves hs c.zero c.tangent
    (b.hol 0 (mem_closedBall_self (p.le.trans hr))) b.zero b.linear
  have m (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (s-2*d)) :
      inverse u s z ∈ closedBall (0:ℂ) s ∧ inverse u s z ∈ closedBall (0:ℂ) r ∧
      f (inverse u s z) ∈ closedBall (0:ℂ) s := by
    have d₁ := a.preimage hz
    have d₂ := closedBall_subset_closedBall (sub_le_self s a.pos.le) d₁
    have d₃ := closedBall_subset_closedBall hr d₂
    refine ⟨d₂,d₃,mem_closedBall_zero_iff.mpr ?_⟩
    linarith [mem_closedBall_zero_iff.mp d₁,b.maps h d₃]
  refine ⟨?_,l.1,l.2,?_⟩
  · intro z hz
    obtain ⟨_,b₁,b₂⟩ := m z hz
    exact (a.reg b₂).comp (f := f ∘ inverse u s) ((b.hol _ b₁).comp (a.analytic hz))
  intro z hz
  let v := inverse u s z
  obtain ⟨b₀,b₁,b₂⟩ := m z hz
  have t : μ*v ∈ closedBall (0:ℂ) s := by
    rw [mem_closedBall_zero_iff,norm_mul,h,one_mul]; exact mem_closedBall_zero_iff.mp b₀
  have q : moved f u s z - μ*z = u (f v) - u (μ*v) := by
    have e := c.solve v (a.inside b₀)
    have w : v + u v = z := a.back hz
    change f v + u (f v) - μ*z = _
    unfold residual at e
    linear_combination μ*w - e
  have p₀ : 0 ≤ M := (norm_nonneg _).trans (a.size _ (a.inside b₀))
  rw [q]
  exact (a.lipschitz b₂ t).trans (mul_le_mul_of_nonneg_left (b.size _ b₁)
    (div_nonneg p₀ a.pos.le))

end Newton
end
end ANNS.ChapterIII.Dynamics
