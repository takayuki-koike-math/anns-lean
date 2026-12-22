module

public import ANNSUedaBridge.WeldingWeightedMaximum

/-! # ANNS III.3.11. A derivative along the frontier controls the full one-sided quotient. -/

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

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

theorem weighted_rem (u : Bornology.IsBounded U) (h : DiffContOnCl ℂ f U)
    (p : Poles U x pole) (q : HasDerivWithinAt f d (frontier U) x)
    (w : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ r → ∀ z ∈ closure U,
      ‖rem f d x z‖*r ≤ ε*‖(z-pole r)*(z-pole t)‖ := by
  have v := rem_diff h d x
  obtain ⟨δ,hδ,n⟩ := rem_near q (half_pos w)
  obtain ⟨B,m⟩ := u.isCompact_closure.exists_bound_of_continuousOn v.continuousOn
  obtain ⟨r,hr,l,g⟩ := small_pole _ _ w hδ B
  refine ⟨r,hr,l,fun t ht k z hz =>
    weighted_max u v (fun _ e => p.two_ne hr l ht (k.trans l) e) hr ?_ hz⟩
  intro y hy
  have j := frontier_subset_closure hy
  rcases lt_or_ge ‖y-x‖ δ with a|a
  · exact weighted_near p hr l ht (k.trans l) j w (n _ hy a)
  exact weighted_far p hr l ht (k.trans l) j w hδ a (m _ j) g

/-- Boundary regularity at a point with an exterior disk. Only a
tangential derivative at the chosen point is needed, with no norm
bound or differentiability assumed on the rest of the boundary. -/
theorem derivative_up_to (u : Bornology.IsBounded U) (h : DiffContOnCl ℂ f U)
    (p : Poles U x pole) (q : HasDerivWithinAt f d (frontier U) x) :
    HasDerivWithinAt f d (closure U) x := by
  apply lift_rem
  intro ε w
  obtain ⟨r,hr,l,n⟩ := weighted_rem u h p q w
  refine ⟨r,hr,fun z hz e => ?_⟩
  by_cases h : z = x
  · simp [h,rem]
  have a : 0 < ‖z-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have b := n _ a e.le z hz
  rw [norm_mul] at b
  apply le_of_mul_le_mul_right _ hr
  calc
    _ ≤ _ := b
    _ ≤ ε * (2*r * (2*‖z-x‖)) := by
      gcongr
      · exact p.from_above hr l e.le
      · exact p.from_above a (e.le.trans l) le_rfl
    _ = _ := by ring

end Welding
end
end ANNS.ChapterIII.Dynamics
