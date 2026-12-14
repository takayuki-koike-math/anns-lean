module

public import ANNS.ChapterI.CWSimplicial

/-! # The coordinate function is independent of the chosen incident cell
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

namespace ANNS.SimplicialStars.Cells

variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
variable (T : Structure X)

theorem positive {ι : Type*} {s : Finset ι} {a : ι → ℝ} (h : a ∈ closedFace s) :
    ∃ v ∈ s, 0 < a v := by
  by_contra! hn
  have hz : ∑ v ∈ s, a v = 0 := Finset.sum_eq_zero
    (fun v hv ↦ le_antisymm (hn v hv) (h.1 v))
  linarith [h.2.2]

theorem inter_face {ι : Type*} {s t : Finset ι} {a : ι → ℝ}
    (hs : a ∈ closedFace s) (ht : a ∈ closedFace t) : a ∈ closedFace (s ∩ t) := by
  refine ⟨hs.1,?_,?_⟩
  · intro v h
    by_cases hv : v ∈ s
    · exact ht.2.1 v (fun hvt ↦ h (Finset.mem_inter.mpr ⟨hv,hvt⟩))
    · exact hs.2.1 v hv
  · rw [← hs.2.2]
    exact Finset.sum_subset Finset.inter_subset_left fun v hv h ↦
      ht.2.1 v (fun hvt ↦ h (Finset.mem_inter.mpr ⟨hv,hvt⟩))

namespace Structure

theorem compatible (x : X) (i j : Index X) (hi : x ∈ disk i) (hj : x ∈ disk j) :
    (T.chart i ⟨x,hi⟩).val = (T.chart j ⟨x,hj⟩).val := by
  obtain ⟨k,hk,h⟩ := T.common i j ⟨x,hi,hj⟩
  have hh := h x (by rw [hk]; exact ⟨hi,hj⟩) hi hj
  exact hh.1.trans hh.2.symm

def coordinates (x : X) : Nodes X → ℝ :=
  (T.chart (exists_disk x).choose ⟨x,(exists_disk x).choose_spec⟩).val

theorem on_disk (x : X) (i : Index X) (hi : x ∈ disk i) :
    T.coordinates x = (T.chart i ⟨x,hi⟩).val :=
  T.compatible x _ i _ hi

theorem on_face {x : X} {i : Index X} (hi : x ∈ disk i) :
    T.coordinates x ∈ closedFace (T.nodes i) := by
  rw [T.on_disk x i hi]
  exact Subtype.property _

theorem injective_on (i : Index X) : InjOn T.coordinates (disk i) := by
  intro x hx y hy he
  rw [T.on_disk x i hx,T.on_disk y i hy] at he
  exact congrArg Subtype.val ((T.chart i).injective (Subtype.ext he))

end Structure

end ANNS.SimplicialStars.Cells
