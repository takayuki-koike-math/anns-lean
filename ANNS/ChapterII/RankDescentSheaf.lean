module

public import ANNS.ChapterII.RankDescentGlue

/-! # ANNS II.3.103. Sheaf of compatible vectors for a GLᵣ-cocycle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}


namespace Cocycle
variable (A : Cocycle X r)

theorem sheaf : A.groups.IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι Q x hx
  change ∀ j, A.tuples (Q j) at x
  choose z hz using A.coord_glue x hx
  have hz' (i : A.I) (j : ι) (D : Opens X) (h : D ≤ Q j) (k : D ≤ A.U i) :
      resVec (le_inf (h.trans (le_iSup Q j)) k) (z i) = resVec (le_inf h k) ((x j).val i) := by
    have e := congrArg (resVec (le_inf h k)) (hz i j)
    rw [resVec_comp] at e
    exact e
  have hg : z ∈ A.tuples (iSup Q) := by
    intro i j D h hi hj
    apply vec_ext (Q := fun k ↦ D ⊓ Q k) (fun _ ↦ inf_le_left) (Descent.Atlas.meet_cover h)
    intro k
    rw [resVec_comp,resVec_act,resVec_comp,g_res,hz' i k _ inf_le_right (inf_le_left.trans hi),
      hz' j k _ inf_le_right (inf_le_left.trans hj)]
    exact (x k).property i j _ inf_le_right (inf_le_left.trans hi) (inf_le_left.trans hj)
  refine ⟨⟨z,hg⟩,fun j ↦ Subtype.ext (funext fun i ↦ hz i j),?_⟩
  intro y hy
  change A.tuples (iSup Q) at y
  apply Subtype.ext
  funext i
  have he : iSup Q ⊓ A.U i ≤ ⨆ j, Q j ⊓ A.U i := by rw [← iSup_inf_eq]
  apply vec_ext (fun j ↦ inf_le_inf (le_iSup Q j) (le_refl _)) he
  intro j
  exact (congrArg (fun a : A.tuples (Q j) ↦ a.val i) (hy j)).trans (hz i j).symm

def moduleSheaf : Modules.Mod X := by
  letI (T : (Opens X)ᵒᵖ) : Module ((ring X).obj.obj T) (A.groups.obj T) :=
    inferInstanceAs (Module (R X T.unop) (A.tuples T.unop))
  exact ⟨PresheafOfModules.ofPresheaf A.groups (fun {_ _} f ↦ A.restrict_smul f.unop.le),A.sheaf⟩

end Cocycle

end ANNS.ChapterII.Ringed.RankDescent
