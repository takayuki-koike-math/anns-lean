module

public import ANNSUedaBridge.FormalCylinderLinear

/-! # ANNS IV.2.10. Base and transverse coordinates in a finite-dimensional polydisc -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalCylinder

open Oka Oka.HolGerm Oka.Grauert.Coordinate
open FormalDisc FormalPrinciple.Change Tower
variable {d r n m l : ℕ}

def base (d r : ℕ) : E (d+r) →L[ℂ] E d :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd r i)

def axis (d r : ℕ) : E d →L[ℂ] E (d+r) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun i : Fin d => (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ))
    (fun _ : Fin r => 0))

theorem base_apply (z : E (d+r)) (i : Fin d) :
    base d r z i = z (Fin.castAdd r i) := rfl

theorem axis_left (z : E d) (i : Fin d) :
    axis d r z (Fin.castAdd r i) = z i := by
  simp [axis]

theorem axis_right (z : E d) (j : Fin r) :
    axis d r z (Fin.natAdd d j) = 0 := by
  simp [axis]

theorem base_axis (z : E d) : base d r (axis d r z) = z :=
  funext (axis_left z)

theorem transverse (z : E (d+r)) :
    (∀ j : Fin r, z (Fin.natAdd d j) = 0) ↔ axis d r (base d r z) = z := by
  refine ⟨fun h => funext (Fin.addCases (fun i => axis_left _ i)
    (fun j => (axis_right _ j).trans (h j).symm)),fun h j => ?_⟩
  exact (congrFun h _).symm.trans (axis_right _ j)

def tailList (d r : ℕ) : List (Fin (d+r)) :=
  (Finset.univ : Finset (Fin r)).toList.map (Fin.natAdd d)

theorem mem_tailList (i : Fin (d+r)) : i ∈ tailList d r ↔ i ∈ range (Fin.natAdd d) := by
  simp [tailList,mem_range]

theorem erase_tail (z : E (d+r)) :
    project (tailList d r) z = axis d r (base d r z) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · have h : Fin.castAdd r k ∉ tailList d r := by
      rw [mem_tailList]
      rintro ⟨j,e⟩
      have := congrArg Fin.val e
      simp only [Fin.val_natAdd,Fin.val_castAdd] at this
      omega
    exact (ite_eq_right h).trans (axis_left (r:=r) (base d r z) k).symm
  · exact (ite_eq_left ((mem_tailList _).mpr (mem_range_self k))).trans (axis_right _ k).symm

theorem erase_on_axis (i : Fin r) (z : E (d+r)) :
    base d r (project [Fin.natAdd d i] z) = base d r z := by
  funext k
  have h : Fin.castAdd r k ∉ [Fin.natAdd d i] := by
    intro t
    have e := congrArg Fin.val (List.mem_singleton.mp t)
    simp only [Fin.val_natAdd,Fin.val_castAdd] at e
    omega
  exact ite_eq_right h

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
