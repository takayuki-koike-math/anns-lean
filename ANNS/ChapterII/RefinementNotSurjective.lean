module

public import ANNS.ChapterII.FourPointCocycle

/-! # ANNS Exercise II.3(iii). A refinement from a one-member cover can fail to be surjective -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech


theorem single_one {X : TopCat.{u}} (P : X.Presheaf AddCommGrpCat.{u}) (x : group P 1 (coarse X)) :
    x = 0 := by
  let K := complex P (coarse X)
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 1)).mp inferInstance x
  apply (zero_one K z).mpr
  refine ⟨0,?_⟩
  rw [map_zero]
  let c : C P (coarse X) 1 := K.iCycles 1 z
  have hc : coboundary P (coarse X) 1 c = 0 := by
    rw [coboundary_eq]
    exact (kernel_one K _).mpr ⟨z,rfl⟩
  change (0 : C P (coarse X) 1) = c
  funext t
  have he : t = ![PUnit.unit,PUnit.unit] := Subsingleton.elim _ _
  rw [he]
  let T := meet (coarse X) ![PUnit.unit,PUnit.unit]
  have h : T ≤ coarse X PUnit.unit := le_top
  exact ((res_id P _).symm.trans
    (cocycle_edges P (coarse X) c hc PUnit.unit PUnit.unit PUnit.unit h h h).1).symm

namespace FourPoint

def refinement : Refinement (coarse X) V := ⟨fun _ ↦ PUnit.unit,fun _ ↦ le_top⟩

theorem exercise_II_3_iii : iSup (coarse X) = ⊤ ∧ iSup V = ⊤ ∧
    ¬ Function.Surjective (pullH F.obj 1 refinement) := by
  refine ⟨coarse_total X,total,?_⟩
  intro hs
  obtain ⟨z,hz⟩ := nonzero
  obtain ⟨x,rfl⟩ := hs z
  rw [single_one F.obj x,map_zero] at hz
  exact hz rfl

end FourPoint

end OrderedCech

end ANNS.ChapterII
