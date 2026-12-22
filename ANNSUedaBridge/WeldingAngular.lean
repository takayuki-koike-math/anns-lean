module

public import ANNSUedaBridge.WeldingApproach

/-! # ANNS III.3.11. Positive speed follows from the side of approach. -/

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

theorem angular_real (hx : x ∈ rim) (hy : f x ∈ rim)
    (m : ∀ᶠ y in 𝓝[inside] x, f y ∈ inside)
    (p : HasDerivWithinAt f d inside x) (ha : 0 < a.re) :
    0 ≤ (a*(x*d/f x)).re := by
  have t := approach_tendsto hx ha
  have e := (hasDerivWithinAt_iff_tendsto_slope.mp p).comp t
  let F (z : ℂ) := (a*(x*z/f x)).re
  have q : Continuous F := by unfold F; fun_prop
  apply ge_of_tendsto ((q.tendsto d).comp e)
  filter_upwards [self_mem_nhdsWithin,t.eventually
    (m.filter_mono (nhdsWithin_mono x (sdiff_subset (t:={x})) ))] with y ht w
  exact approach_nonneg hx hy ha ht w

theorem angular_positive (hx : x ∈ rim) (hy : f x ∈ rim)
    (m : ∀ᶠ y in 𝓝[inside] x, f y ∈ inside)
    (p : HasDerivWithinAt f d inside x) (q : d ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ x*d = (r:ℂ)*f x := by
  have h := unit_ne hy
  obtain ⟨r,w,v⟩ := half_plane (fun _ => angular_real hx hy m p)
    (div_ne_zero (mul_ne_zero (unit_ne hx) q) h)
  exact ⟨r,w,(div_eq_iff h).mp v⟩

theorem positive_of_inside (t : MapsTo k rim rim)
    (m : ∀ x ∈ rim, ∀ᶠ y in 𝓝[inside] x, k y ∈ inside)
    (s : ∀ x ∈ rim, ∃ d, d ≠ 0 ∧ HasDerivWithinAt k d inside x) : Positive k := by
  intro x hx
  obtain ⟨d,w,p⟩ := s _ hx
  obtain ⟨r,h,e⟩ := angular_positive hx (t hx) (m x hx) p w
  exact ⟨r,d,h,p.mono rim_in,e⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
