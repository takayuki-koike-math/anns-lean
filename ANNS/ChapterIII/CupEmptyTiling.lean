module

public import ANNS.ChapterIII.CupTopParameters

/-! # The empty top-dimensional tiling -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Function
open ANNS.Integral.SimplicialCochains
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry

variable {M : TopCat.{0}} {A : Atlas M} {n : ℕ} [IsEmpty M] [CompactSpace M] [T2Space M]

/-- The empty chain has no faces and covers the empty space in every degree. -/
theorem triangulable_empty_degree (A : Atlas M) (p : ℕ) : Triangulable A p := by
  let s : Fin 0 → ModelSpace p → M := Fin.elim0
  let o : Fin 0 → ℤ := Fin.elim0
  intro I B hB
  refine TopParameters.triangulable (A:=A) s o (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    ?_ (fun i => Fin.elim0 i) (fun {i _} _ => Fin.elim0 i) ?_ B hB
  · intro m _
    simp [chain]
  · exact eq_univ_of_forall fun x => isEmptyElim x

theorem triangulable_of_empty (_b : A.Pure n) : Triangulable A (2*n) :=
  triangulable_empty_degree A (2*n)

end ANNS.ChapterIII.IntersectionCup
