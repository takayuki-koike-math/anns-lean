module

public import ANNSUedaBridge.WeldingVelocity

/-! # ANNS III.3.11. Disjoint sides cannot have overlapping first-order directions. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {c q s : ℝ → ℂ} {t : ℝ}

theorem DisjointSides.separation (m : DisjointSides f g) (p : Outer g)
    (hy : y ∈ rim) (hx : x ∈ rim) (v : f x = g y)
    (u : HasDerivWithinAt f d inside x) (w : HasDerivWithinAt g e outside y)
    (r : e ≠ 0) (hb : 0 < b.re) (ha : 0 < a.re) :
    d * -(a*x) ≠ e * (b*y) := by
  intro eqn
  have c : Tendsto (depart y b) (𝓝[>] 0) (𝓝[outside \ {y}] y) := by
    refine moving hy hb ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mem_closedBall_self (mul_nonneg (le_of_lt (show 0 < t from ht)) (half_pos hb).le)
  obtain ⟨s,t⟩ := m.minimum p hy hx hb ha
  have t₁ := t.mono fun _ i => i.1
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have i := speed_limit u (approach_tendsto hx ha)
    (show Tendsto (speed (approach x a) x) (𝓝[>] 0) (𝓝 (-(a*x)))
      from tendsto_const_nhds.congr' (h.mono fun _ j => (approach_speed j).symm))
  rw [v,eqn] at i
  have j := speed_limit w c
    (show Tendsto (speed (depart y b) y) (𝓝[>] 0) (𝓝 (b*y))
      from tendsto_const_nhds.congr' (h.mono fun _ j => (depart_speed j).symm))
  have k := same_speed (s := g ∘ s) (t.mono fun _ b => b.2) i j
  exact off_center hb t₁ (speed_reverse w r
    (moving hy hb (t₁.mono fun _ q => sphere_subset_closedBall q)) k)

end Welding
end
end ANNS.ChapterIII.Dynamics
