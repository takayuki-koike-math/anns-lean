module

public import ANNS.ChapterII.FaceNeighborhoodRigid
public import ANNS.ChapterII.FaceNeighborhoodSequence

/-! # ANNS II.3.118. The finite good stages are Leray over their own unions. -/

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
open Comparison.Trace
attribute [local instance] OrderedCech.has_ext
variable {F : AbSheaf X}


namespace GoodFamily

variable (P : GoodFamily Z) (q : ℕ) (t : Fin (q+1) → P.J)

theorem lift_intersection :
    liftOpen P.area (meet (tr (X := X) P.area ∘ P.U) t) = meet P.U t := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hx
  · intro x hx
    exact ⟨⟨x,Opens.mem_iSup.mpr ⟨t 0,hx 0⟩⟩,hx,rfl⟩

theorem contractible (h : (meet (tr (X := X) P.area ∘ P.U) t :
    Set (TopCat.of (P.area : Set X))).Nonempty) :
    ContractibleSpace (meet (tr (X := X) P.area ∘ P.U) t) := by
  obtain ⟨x,hx⟩ := h
  apply (dropToOpen P.area _).contractibleSpace_iff.mp
  rw [P.lift_intersection]
  exact P.good.contractible_meet q t ⟨x.val,hx⟩

include T in
theorem on_union (hr : Rigid F) : Along.OnUnion F P.U := by
  have := metric T
  let : MetricSpace X := metrizableSpaceMetric X
  refine ⟨(tr_cover_iff (X := X) P.area P.U).mpr (Set.Subset.refl _),?_⟩
  intro n t ht m hm
  let A : Opens (TopCat.of (P.area : Set X)) := meet (tr (X := X) P.area ∘ P.U) t
  have ha : ContractibleSpace A := P.contractible n t ht
  have hg : GoodRefinements (TopCat.of (A : Set (TopCat.of (P.area : Set X)))) :=
    goodRefinements_of_basis (T.homeomorph.isOpenEmbedding.comp
      (P.area.isOpen.isOpenEmbedding_subtypeVal.comp A.isOpen.isOpenEmbedding_subtypeVal))
      Barycentric.cell Barycentric.isOpen_cell Barycentric.mem_cell Barycentric.cell_basis
      (fun _ x m ↦ Barycentric.intersection_contractible x m)
  cases m with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ m => exact rigid_open_positive _ A (hr.open_trace P.area A ha) hg m

def stage (hr : Rigid F) : Along.Stage Z F :=
  ⟨P.J,P.finite,P.U,P.covers,P.on_union T hr⟩

end GoodFamily

end ANNS.ChapterII.FaceNeighborhood
