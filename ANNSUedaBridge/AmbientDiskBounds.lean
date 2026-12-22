module

public import ANNSUedaBridge.CremerFormalZero
public import ANNSUedaBridge.WeldingQuadratic
public import ANNSUedaBridge.WeldingDensity
public import ANNSUedaBridge.WeldingInverse
public import ANNSUedaBridge.WeldingUnivalent

/-! # ANNS III.3.10. Finite subdiscs of a possibly unbounded rotation domain on p. 565. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SiegelDisc
open Schroeder ANNS.ChapterIII.SmallCycles
open scoped ENNReal NNReal
variable {μ x y z : ℂ} {f g h k : ℂ → ℂ} {p q : Series} {U V : Set ℂ}
  {r s : ℝ} {R S : ℝ≥0∞} {n : ℕ}
theorem mem_iff : z ∈ eball (0:ℂ) R ↔ ENNReal.ofReal ‖z‖ < R := by
  rw [mem_eball,edist_dist,dist_zero_right]

theorem mul_mem (h : ‖x‖ ≤ 1) (u : z ∈ eball (0:ℂ) R) : x*z ∈ eball (0:ℂ) R :=
  mem_iff.mpr ((ENNReal.ofReal_le_ofReal (by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg z) h)).trans_lt (mem_iff.mp u))

theorem inner_ball (u : z ∈ eball (0:ℂ) R) :
    ∃ r : ℝ, 0 < r ∧ z ∈ ball (0:ℂ) r ∧ ENNReal.ofReal r < R := by
  obtain ⟨r,_,v,l⟩ := ENNReal.lt_iff_exists_real_btwn.mp (mem_iff.mp u)
  have t := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mp v
  exact ⟨r,(norm_nonneg _).trans_lt t,mem_ball_zero_iff.mpr t,l⟩

theorem closed_subset (s : ENNReal.ofReal r < R) : closedBall (0:ℂ) r ⊆ eball 0 R :=
  fun _ h => mem_iff.mpr ((ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.mp h)).trans_lt s)

theorem eqOn (a : AnalyticOnNhd ℂ f (eball 0 R)) (b : AnalyticOnNhd ℂ g (eball 0 R))
    (e : f =ᶠ[𝓝 0] g) : EqOn f g (eball (0:ℂ) R) := by
  intro z hz
  obtain ⟨r,v,w,t⟩ := inner_ball hz
  have l := ball_subset_closedBall.trans (closed_subset t)
  exact (a.mono l).eqOn_of_preconnected_of_eventuallyEq (b.mono l)
    (convex_ball _ _).isPreconnected (mem_ball_self v) e w
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
