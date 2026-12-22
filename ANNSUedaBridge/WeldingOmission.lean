module

public import ANNSUedaBridge.WeldingMoving

/-! # ANNS III.3.11. Omitted values and exterior tangent disks. -/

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

/-- Near the parameter circle the exterior map misses the open interior image. -/
def DisjointSides (f g : ℂ → ℂ) : Prop :=
  ∀ x ∈ rim, ∀ᶠ z in 𝓝 x, 1 < ‖z‖ → g z ∉ f '' ball 0 1

theorem DisjointSides.minimum (m : DisjointSides f g) (p : Outer g)
    (hy : y ∈ rim) (hx : x ∈ rim) (hb : 0 < b.re) (ha : 0 < a.re) :
    ∃ c : ℝ → ℂ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      c t ∈ sphere (depart y b t) (t*(b.re/2)) ∧
      ‖g (c t)-f (approach x a t)‖ ≤ ‖g (depart y b t)-f (approach x a t)‖ := by
  let P (t : ℝ) (z : ℂ) := z ∈ sphere (depart y b t) (t*(b.re/2)) ∧
      ‖g z-f (approach x a t)‖ ≤ ‖g (depart y b t)-f (approach x a t)‖
  have u : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ z, P t z := by
    filter_upwards [self_mem_nhdsWithin,depart_near (m y hy) b,
      depart_near (p y hy) b,approach_strict hx ha] with t ht h q l
    refine min_sphere (mul_pos ht (half_pos hb)) (fun z hz => ?_) (fun z hz e => ?_)
    · have i := depart_mem hy hb ht hz
      have n : outside ∈ 𝓝 z := (continuous_norm.continuousAt.eventually
        (lt_mem_nhds i)).mono (fun _ w => w.le)
      exact ((q _ hz i.le).differentiableAt n).differentiableWithinAt
    · exact h z hz (depart_mem hy hb ht hz) ⟨_,mem_ball_zero_iff.mpr l,e.symm⟩
  let c (t : ℝ) := if w : ∃ z, P t z then Classical.choose w else 0
  refine ⟨c,u.mono fun t h => ?_⟩
  change P t (c t)
  rw [show c t = _ from dite_eq_left h]
  exact Classical.choose_spec h

end Welding
end
end ANNS.ChapterIII.Dynamics
