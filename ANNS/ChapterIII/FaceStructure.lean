module

public import ANNS.ChapterIII.FaceNodes

/-! # Recovering simplicial charts from a locally finite triangulation

The charts have the same coordinate formula on every overlap.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace CWBridge

variable (T : Triangulation X ι)

theorem disk_eq (i : Faces T.complex) :
    letI := complex T
    Cells.disk (X := X) i = patch T i.2.val := (cm T i.2).image

theorem interior_eq (i : Faces T.complex) :
    letI := complex T
    Cells.interiorCell i = stratum T i.2.val := cm_open T i.2

def chart (i : Faces T.complex) :
    letI := complex T
    Cells.disk (X := X) i ≃ₜ closedFace (nodes i.2) :=
  ((Homeomorph.setCongr (disk_eq T i)).trans
    (coords T i.2.property.1)).trans (FaceDisk.relabel (nodeEquiv i.2))

theorem chart_val (i : Faces T.complex) :
    letI := complex T
    ∀ x : Cells.disk (X := X) i, (chart T i x).val = fun v => (T.homeomorph x.val).val (label v) := by
  let := complex T
  intro x
  funext v
  change FaceDisk.transfer (nodeEquiv i.2) (T.homeomorph x.val).val v = _
  by_cases hv : v ∈ nodes i.2
  · rw [FaceDisk.transfer,dite_eq_left hv]
    rfl
  · rw [FaceDisk.transfer,dite_eq_right hv]
    have hx : x.val ∈ patch T i.2.val := (disk_eq T i) ▸ x.property
    exact (hx.2.1 _ (mt (nodes_mem _ _).mpr hv)).symm

def structureOf :
    letI := complex T
    Cells.Structure X := by
  letI := complex T
  refine ⟨?_,fun i => nodes i.2,?_,fun i => (size i.2).trans i.2.property.2,
    chart T,?_,?_⟩
  · refine (locally_finite T).subset ?_
    intro i
    rw [interior_eq T i]
    exact fun _ hx => hx.1
  · intro i v
    change _ ↔ Cells.disk (X := X) ⟨0,v⟩ ⊆ Cells.disk (X := X) i
    rw [disk_eq T ⟨0,v⟩,disk_eq T i]
    exact nodes_iff T i.2 v
  · intro i v hv hc
    obtain ⟨j,hj⟩ := facet i.2 v hv hc
    refine ⟨j,?_⟩
    ext w
    rw [hj]
    simp only [Finset.mem_erase]
  · intro i j h
    rw [disk_eq T i,disk_eq T j] at h
    obtain ⟨k,hk⟩ := common T i j h
    refine ⟨k,?_,?_⟩
    · rw [disk_eq T k,disk_eq T i,disk_eq T j,hk]
    · intro x hx hi hj
      rw [chart_val T i,chart_val T j,chart_val T k]
      exact ⟨rfl,rfl⟩

end CWBridge
end ANNS.ChapterIII.Triangulations
