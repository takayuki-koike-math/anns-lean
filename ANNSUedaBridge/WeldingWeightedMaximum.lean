module

public import ANNSUedaBridge.WeldingWeight

/-! # ANNS III.3.11. Pushing an estimate from the frontier to the closure. -/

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

theorem weighted_max (u : Bornology.IsBounded U) (h : DiffContOnCl ℂ f U)
    (s : ∀ z ∈ closure U, (z-a)*(z-b) ≠ 0) (e : 0 < r)
    (m : ∀ z ∈ frontier U, ‖f z‖*r ≤ ε*‖(z-a)*(z-b)‖) (hz : z ∈ closure U) :
    ‖f z‖*r ≤ ε*‖(z-a)*(z-b)‖ := by
  let F (z : ℂ) := f z / ((z-a)*(z-b))
  have v : DiffContOnCl ℂ F U :=
    ⟨h.differentiableOn.div
       ((differentiableOn_id.sub_const a).mul (differentiableOn_id.sub_const b))
       (fun z v => s z (subset_closure v)),
     h.continuousOn.div
       ((continuousOn_id.sub continuousOn_const).mul (continuousOn_id.sub continuousOn_const)) s⟩
  have q (y) (hy : y ∈ closure U) :
      ‖F y‖ ≤ ε/r ↔ ‖f y‖*r ≤ ε*‖(y-a)*(y-b)‖ := by
    unfold F
    rw [norm_div,div_le_div_iff₀ (norm_pos_iff.mpr (s _ hy)) e]
  exact (q _ hz).mp (Complex.norm_le_of_forall_mem_frontier_norm_le u v
    (fun y w => (q y (frontier_subset_closure w)).mpr (m y w)) hz)

end Welding
end
end ANNS.ChapterIII.Dynamics
