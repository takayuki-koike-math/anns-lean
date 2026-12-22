module

public import ANNSUedaBridge.TransferStability

/-! # ANNS III.3.12. Propagation of linearization without a straightening theorem. -/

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
namespace Transfer
variable {r R δ s : ℝ} {a b c z w : ℂ} {f g : ℂ → ℂ} {n m : ℕ} {F : ℂ × ℂ → ℂ}


/-- Linearization of a single fibre controls all iterates simultaneously
on an explicit common ball once a confinement radius at 0 is known. -/
theorem Family.from_linearizing (d : Family F r R)
    (hu : ‖deriv (fun z => F (0,z)) 0‖ = 1)
    (hg : Linearizing (fun z => F (0,z)) (deriv (fun z => F (0,z)) 0) g) :
    ∃ δ, 0 < δ ∧ ∀ a : ℂ, ‖a‖ ≤ r/2 → Confined (fun z => F (a,z)) δ R := by
  obtain ⟨δ,hδ,hle,h⟩ := confined_of_linearizing
    (d.disk _ (mem_ball_self d.pos)).germ hu hg d.radius
  exact ⟨_,div_pos (pow_pos hδ 3) (pow_pos d.radius 2),fun _ => d.uniform hδ hle h⟩

theorem Family.linearizes (d : Family F r R)
    (hu : ∀ t ∈ ball 0 r, ‖deriv (fun z => F (t,z)) 0‖ = 1)
    (hg : Linearizing (fun z => F (0,z)) (deriv (fun z => F (0,z)) 0) g) (ha : ‖a‖ ≤ r/2) :
    ∃ k, Linearizing (fun z => F (a,z)) (deriv (fun z => F (a,z)) 0) k := by
  obtain ⟨δ,hδ,h⟩ := d.from_linearizing (hu 0 (mem_ball_self d.pos)) hg
  have ht := mem_ball_zero_iff.mpr (ha.trans_lt (half_lt_self d.pos))
  have he := d.disk a ht
  exact (h a ha).linearizes hδ d.radius
    (he.analytic.differentiableOn.mono ball_subset_closedBall) he.zero (hu a ht)

end Transfer
end
end ANNS.ChapterIII.Dynamics
