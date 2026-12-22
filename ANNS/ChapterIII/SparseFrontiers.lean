module

public import ANNS.ChapterIII.DiscreteIdentification
public import ANNS.ChapterIII.FrontierCells

/-! # Locally finite simultaneous triangulations with small cells -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


open CWBridge
variable {J : Type} {B : J → Set X}

theorem sparse_locally_finite_union (hl : LocallyFinite B)
    (hf : ∀ j, Sparse (B j)) : Sparse (⋃ j, B j) := by
  intro K hk
  refine ((hl.finite_nonempty_inter_compact hk).biUnion
    (t := fun j => B j ∩ K) (fun j _ => hf j K hk)).subset ?_
  rintro x ⟨hx,hx'⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact mem_iUnion₂.mpr ⟨j,⟨x,hj,hx'⟩,hj,hx'⟩

theorem Marked.adapted [T2Space X] (h : Marked X)
    (hb : ∀ j, IsClosed (B j)) (hf : Sparse (⋃ j, frontier (B j)))
    {V : X → Set X} (hv : ∀ x, V x ∈ 𝓝 x) :
    ∃ c : Topology.CWComplex (univ : Set X), letI := c
    ∃ T : Cells.Structure X,
        (∀ j, Adapted (B j)) ∧
        (∀ j, ChapterII.FaceNeighborhood.IsSubcomplex T.triangulation (B j)) ∧
        ∀ i, ∃ x, Cells.disk (X := X) i ⊆ V x := by
  obtain ⟨ι,T,ht,hm⟩ := h V hv _ hf
  let := complex T
  have ha (j : J) : Adapted (B j) :=
    adapted_marked T (hb j) (fun z hz => hm z (mem_iUnion.mpr ⟨j,hz⟩))
  refine ⟨complex T,structureOf T,ha,fun j => as_faces _ (hb j) (ha j),?_⟩
  intro i
  rw [disk_eq T i]
  exact ht ⟨i.2.val,i.2.property.1⟩

end ANNS.ChapterIII.Triangulations
