module

public import ANNSUedaBridge.WeldingMoveAt
public import ANNS.ChapterIII.RiemannMapTheorem
public import Mathlib.Analysis.Convex.Contractible

/-! # ANNS III.3.11. Contractibility and III.2.176 for the exterior. -/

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
variable {H : unitInterval × ℂ → ℂ}

open ContinuousMap
open ANNS.ChapterIII

theorem JordanDisk.contractible (q : JordanDisk f) (j : f 0 = 0) :
    ContractibleSpace (basin f) := by
  obtain ⟨H,p⟩ := q.pushes
  let i : C(basin f, ℂ) := ⟨Subtype.val,continuous_subtypeVal⟩
  let r : C(ℂ,basin f) := ⟨fun z => ⟨move H (1,retract f z),p.moved q (q.retract_maps j z)⟩,
    (p.final_cont q j).subtype_mk _⟩
  have a : (ContinuousMap.id (basin f)).Homotopic (r.comp i) := by
    refine ⟨⟨⟨fun z => ⟨move H (z.1,z.2),p.in_basin z.2.property z.1⟩,
      (p.motion_cont j).subtype_mk _⟩,fun x => ?_,fun x => ?_⟩⟩
    · exact Subtype.ext (p.move_start _)
    apply Subtype.ext
    change move H (1,x) = move H (1,retract f x)
    rw [retract_id (basin_sub x.property)]
  have n : (r.comp i).Nullhomotopic :=
    ((id_nullhomotopic ℂ).comp_right r).comp_left i
  obtain ⟨z,b⟩ := n
  exact (contractible_iff_id_nullhomotopic (basin f)).mpr ⟨z,a.trans b⟩

theorem JordanDisk.simply_connected (q : JordanDisk f) (j : f 0 = 0) :
    IsSimplyConnected (basin f) := by
  let := q.contractible j
  exact SimplyConnectedSpace.ofContractible (basin f)

theorem JordanDisk.uniformize (q : JordanDisk f) (j : f 0 = 0) :
    ∃ F G : ℂ → ℂ, Biholomorphic F G (basin f) (ball 0 1) ∧ F 0 = 0 :=
  Uniformization.riemann_mapping_at q.open_basin (q.simply_connected j)
    (q.nonempty_obstacle j) (basin_zero f)

end Welding
end
end ANNS.ChapterIII.Dynamics
