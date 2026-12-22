module

public import ANNSUedaBridge.WeldingOutsideChart

/-! # ANNS III.3.11. Both sides accumulate on the same smooth boundary. -/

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

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII

theorem ocean_outside : ocean ⊆ outside := fun z h => (show 1 < ‖z‖ from h).le

theorem ocean_closed : closure ocean = outside := by
  refine Subset.antisymm (closure_minimal ocean_outside
    (isClosed_le continuous_const continuous_norm)) ?_
  intro z hz
  rcases (show 1 ≤ ‖z‖ from hz).eq_or_lt with h|h
  · exact closure_mono (show belt ⊆ ocean from fun _ i => i.1) (rim_belt h.symm)
  exact subset_closure h

theorem JordanDisk.outer_close (p : JordanDisk f) : closure (filled f)ᶜ = (domain f)ᶜ := by
  apply Subset.antisymm (closure_minimal
    (compl_subset_compl.mpr (image_mono ball_inside)) p.open_domain.isClosed_compl)
  intro x hx
  by_cases m : x ∈ filled f
  · have q : x ∈ edge f := by
      rw [← p.frontier,p.open_domain.frontier_eq,p.close];exact ⟨m,hx⟩
    obtain ⟨a,r,hr,b⟩ := p.local_push q
    apply mem_closure_of_tendsto (shift_at x a)
    filter_upwards [Ioc_mem_nhdsGT hr] with t ht
    exact b.self_of_nhds hx t ht
  exact subset_closure m

theorem JordanDisk.outer_edge (p : JordanDisk f) : _root_.frontier (filled f)ᶜ = edge f := by
  rw [p.precompact.isClosed.isOpen_compl.frontier_eq,p.outer_close,← p.frontier,
    p.open_domain.frontier_eq,p.close]
  exact by ext; simp [and_comm]

theorem closed_image (c : ContinuousOn g outside)
    (l : Tendsto g (cocompact ℂ) (cocompact ℂ)) : IsClosed (g '' outside) := by
  have r : IsClosed outside := isClosed_le continuous_const continuous_norm
  rw [← range_domRestrict]
  exact (isProperMap_iff_tendsto_cocompact.mpr ⟨c.domRestrict,
    l.comp r.isClosedEmbedding_subtypeVal.tendsto_cocompact⟩).isClosed_range

end Welding
end
end ANNS.ChapterIII.Dynamics
