module

public import ANNS.ChapterII.FaceNeighborhoodCompact
public import ANNS.ChapterII.CompactFrechetCofinal
public import ANNS.ChapterII.ConvexGoodTriangulation

/-! # ANNS II.3.118. Finite good refinements around arbitrary compact subsets, with control of closures. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open SimplicialStars Set Topology Filter
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped Classical
universe u v
variable {X : TopCat.{u}} {ι : Type v} {Z : Set X} {κ : Type u}
    (T : Triangulation X ι)


open Barycentric

def patch (x : X) (n : ℕ) : Opens X :=
  ⟨T.homeomorph ⁻¹' cell (T.homeomorph x) n,
    (isOpen_cell _ _).preimage T.homeomorph.continuous⟩

theorem good_patches (x : κ → X) (n : κ → ℕ) :
    Good (X := X) (fun i ↦ patch T (x i) (n i)) := by
  intro q t ht
  let V := ⋂ j,cell (T.homeomorph (x (t j))) (n (t j))
  let e : (⋂ j, sets (X := X) (fun i ↦ patch T (x i) (n i)) (t j)) ≃ₜ V :=
    T.homeomorph.subtype (fun y ↦ by simp only [V,mem_iInter]; rfl)
  obtain ⟨y,hy⟩ := ht
  exact e.contractibleSpace_iff.mpr
    (intersection_contractible _ _ ⟨_,(e ⟨y,hy⟩).property⟩)

theorem patch_between (x : X) (V : Opens X) (h : x ∈ V) :
    ∃ m, IsCompact (closure (patch T x m : Set X)) ∧
      closure (patch T x m : Set X) ⊆ (V : Set X) := by
  have := metric T
  have := locally_compact T
  obtain ⟨K,hk,hi,hs⟩ := exists_compact_between (isCompact_singleton (x := x))
    V.isOpen (singleton_subset_iff.mpr h)
  obtain ⟨m,hm⟩ := cell_basis (T.homeomorph x)
    (isOpen_interior.preimage T.homeomorph.symm.continuous)
    (by rw [mem_preimage,T.homeomorph.symm_apply_apply]; exact hi (mem_singleton x))
  have hK : closure (patch T x m : Set X) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro y hy
    have a : T.homeomorph.symm (T.homeomorph y) ∈ interior K := hm hy
    rw [T.homeomorph.symm_apply_apply] at a
    exact interior_subset a
  exact ⟨m,hk.of_isClosed_subset isClosed_closure hK,hK.trans hs⟩

end ANNS.ChapterII.FaceNeighborhood
