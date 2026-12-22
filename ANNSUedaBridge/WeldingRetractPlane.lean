module

public import ANNSUedaBridge.WeldingRetraction

/-! # ANNS III.3.11. The inverted closed exterior is a retract of the plane. -/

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

def retract (f : ℂ → ℂ) : ℂ → ℂ :=
  (shell f).piecewise id (fun z => (returnEdge f z)⁻¹)

theorem retract_id (hy : y ∈ shell f) : retract f y = y :=
  piecewise_eq_of_mem _ _ _ hy

theorem JordanDisk.on_shell (p : JordanDisk f) (hy : y ∈ shell f) (b : y ∉ basin f) :
    y⁻¹ ∈ edge f := by
  rw [← p.frontier,p.open_domain.frontier_eq,p.close]
  exact ⟨(outside_basin b).2,hy.resolve_left (outside_basin b).1⟩

theorem JordanDisk.project (p : JordanDisk f) (hy : y ∈ shell f) (b : y ∉ basin f) :
    (returnEdge f y)⁻¹ = y := by
  obtain ⟨x,hx,e⟩ := p.on_shell hy b
  rw [returnEdge,← e,inverse_at p.inj (rim_in hx),radial_at hx,e,inv_inv]

theorem JordanDisk.retract_maps (p : JordanDisk f) (h : f 0 = 0) (y : ℂ) :
    retract f y ∈ shell f := by
  by_cases t : y ∈ shell f
  · rwa [retract_id t]
  rw [retract,piecewise_eq_of_notMem _ _ _ t]
  exact Or.inr (by rw [inv_inv];exact p.exclude (p.on_edge h (fun a => t (basin_sub a))))

theorem JordanDisk.retract_cont (p : JordanDisk f) (h : f 0 = 0) : Continuous (retract f) := by
  have q : closure (shell f)ᶜ ⊆ (basin f)ᶜ :=
    closure_minimal (compl_subset_compl.mpr basin_sub) p.open_basin.isClosed_compl
  refine continuous_piecewise (fun y hy => ?_) continuousOn_id
    (((p.return_cont h).inv₀ (fun z hz e => p.zero_out h (e ▸ p.on_edge h hz))).mono q)
  rw [frontier_eq_closure_inter_closure,p.closed_shell.closure_eq] at hy
  exact (p.project hy.1 (q hy.2)).symm

end Welding
end
end ANNS.ChapterIII.Dynamics
