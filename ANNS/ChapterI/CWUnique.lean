module

public import ANNS.ChapterI.CWPoint

/-! # Common faces imply global injectivity of barycentric coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter Topology.RelCWComplex
open scoped Classical
universe u v w

namespace ANNS.SimplicialStars.Cells.Structure

variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
variable (T : Structure X)

theorem realize_face (i : Index X) {a : Nodes X → ℝ} (h : a ∈ closedFace (T.nodes i)) :
    ∃ x ∈ disk i, T.coordinates x = a := by
  let x := (T.chart i).symm ⟨a,h⟩
  refine ⟨x.val,x.property,?_⟩
  rw [T.on_disk _ i x.property]
  exact congrArg Subtype.val ((T.chart i).apply_symm_apply ⟨a,h⟩)

theorem meet {i j : Index X} {a : Nodes X → ℝ}
    (hi : a ∈ closedFace (T.nodes i)) (hj : a ∈ closedFace (T.nodes j)) :
    ∃ k, disk k = disk i ∩ disk j ∧ T.nodes k = T.nodes i ∩ T.nodes j := by
  obtain ⟨v,hv,_⟩ := positive (inter_face hi hj)
  have h : zeroCell v ⊆ disk i ∩ disk j :=
    subset_inter ((T.nodes_iff i v).mp (Finset.mem_inter.mp hv).1)
      ((T.nodes_iff j v).mp (Finset.mem_inter.mp hv).2)
  obtain ⟨k,hk,_⟩ := T.common i j ((closedCell_nonempty 0 v).mono h)
  refine ⟨k,hk,?_⟩
  ext w
  rw [Finset.mem_inter,T.nodes_iff,T.nodes_iff,T.nodes_iff,hk]
  exact subset_inter_iff

theorem coordinates_injective : Injective T.coordinates := by
  intro x y he
  obtain ⟨i,hi⟩ := exists_disk x
  obtain ⟨j,hj⟩ := exists_disk y
  have h := T.on_face hi
  have h' : T.coordinates x ∈ closedFace (T.nodes j) := he.symm ▸ T.on_face hj
  obtain ⟨k,hk,he'⟩ := T.meet h h'
  obtain ⟨z,hz,ha⟩ := T.realize_face k (a := T.coordinates x)
    (by rw [he']; exact inter_face h h')
  rw [hk] at hz
  exact (T.injective_on i hi hz.1 ha.symm).trans (T.injective_on j hz.2 hj (ha.trans he))

end ANNS.SimplicialStars.Cells.Structure
