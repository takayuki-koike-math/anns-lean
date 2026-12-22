module

public import ANNSUedaBridge.AbelSummability

/-! # ANNS III.3.16. The general half-plane theorem under a summable derivative bound. -/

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

namespace Fatou
variable {f E : ℂ → ℂ} {x y z w : ℂ} {R C p : ℝ} {n m k : ℕ} {ε : ℕ → ℝ}

variable {N : ℕ} {r : ℝ}

/-- If the derivative of the error is O(|z|^(-p)) with p>1, its tail
gives a quarter bound on every sufficiently far right half-plane. -/
theorem control_far (h : Tendsto f right (𝓝 0)) (hc : 0 ≤ C) (hp : 1 < p)
    (hd : ∀ᶠ z in right, AnalyticAt ℂ f z ∧ ‖deriv f z‖ ≤ C * (‖z‖ ^ p)⁻¹) :
    ∃ R : ℝ, 0 < R ∧ ∀ r, R ≤ r → ∃ ε, Control f r ε := by
  obtain ⟨s,hs,v⟩ := on_half (hd.and (increment_small (shift_increment h)))
  obtain ⟨N,hn,hN⟩ := tail_quarter C p
  refine ⟨max s (N:ℝ),hs.trans_le (le_max_left _ _),?_⟩
  intro r hr
  have u := (max_le_iff.mp hr).1
  have w := (max_le_iff.mp hr).2
  have y : (N:ℝ) ≤ 2*r := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  refine ⟨fun n => pSeries C p (n+N),fun z hz => (v z (half_lower u hz)).1.1,
    fun z hz => (v z (half_lower u hz)).2.1,h,?_,
    (summable_nat_add_iff N).mpr (series_summable C hp),hN,?_⟩
  · intro i
    unfold pSeries
    positivity
  intro n z hz
  have t := half_lower (u.trans (le_add_of_nonneg_right (by positivity))) hz
  exact (v z t).1.2.trans (series_bound hp hc hn y hz)

theorem coordinate_far (h : Tendsto f right (𝓝 0)) (hc : 0 ≤ C) (hp : 1 < p)
    (hd : ∀ᶠ z in right, AnalyticAt ℂ f z ∧ ‖deriv f z‖ ≤ C * (‖z‖ ^ p)⁻¹) :
    ∃ R : ℝ, 0 < R ∧ ∀ r, R ≤ r →
      ∀ w ∈ Half r, Coordinate (shift f) (Half r) (potential f w) := by
  obtain ⟨s,hs,u⟩ := control_far h hc hp hd
  refine ⟨s,hs,?_⟩
  intro r hr w hw
  obtain ⟨_,hε⟩ := u r hr
  exact hε.coordinate hw

end Fatou
end
end ANNS.ChapterIII.Dynamics
