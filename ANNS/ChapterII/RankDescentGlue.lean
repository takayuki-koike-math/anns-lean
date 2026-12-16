module

public import ANNS.ChapterII.RankDescentTuples
public import ANNS.ChapterII.RingedTuples

/-! # ANNS II.3.103. Descent for the vector coordinates, without separation conditions on the space. -/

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

variable {ι : Type u} {Q : ι → Opens X}

theorem vec_ext (h : ∀ i, Q i ≤ T) (cover : T ≤ iSup Q) (x y : Fin r → R X T)
    (e : ∀ i, resVec (h i) x = resVec (h i) y) : x = y := by
  funext l
  exact X.sheaf.eq_of_locally_eq' Q T (fun i ↦ homOfLE (h i)) cover (x l) (y l)
    (fun i ↦ congrFun (e i) l)

theorem vec_glue (h : ∀ i, Q i ≤ T) (cover : T ≤ iSup Q) (x : ∀ i, Fin r → R X (Q i))
    (e : ∀ i j, resVec (inf_le_left : Q i ⊓ Q j ≤ Q i) (x i) = resVec inf_le_right (x j)) :
    ∃ z : Fin r → R X T, ∀ i, resVec (h i) z = x i := by
  have H (l : Fin r) : ∃ a : R X T, ∀ i, resR (h i) a = x i l :=
    (X.sheaf.existsUnique_gluing' Q T (fun i ↦ homOfLE (h i)) cover
      (fun i ↦ x i l) (fun i j ↦ congrFun (e i j) l)).exists
  choose a ha using H
  exact ⟨a,fun i ↦ funext (fun l ↦ ha l i)⟩

namespace Cocycle
variable (A : Cocycle X r)

def groups : X.carrier.Presheaf AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of (A.tuples T.unop)
  map f := AddCommGrpCat.ofHom (A.restrict f.unop.le)
  map_id _ := AddCommGrpCat.ext (fun x ↦ Subtype.ext (funext fun i ↦ resVec_id (x.val i)))
  map_comp f g := AddCommGrpCat.ext (fun x ↦ Subtype.ext (funext fun i ↦
    (resVec_comp (inf_le_inf g.unop.le (le_refl (A.U i)))
      (inf_le_inf f.unop.le (le_refl (A.U i))) (x.val i)).symm))

theorem coord_glue (x : ∀ j, A.tuples (Q j))
    (hx : TopCat.Presheaf.IsCompatible A.groups Q x) (i : A.I) :
    ∃ z : Fin r → R X (iSup Q ⊓ A.U i), ∀ j,
      resVec (inf_le_inf (le_iSup Q j) (le_refl (A.U i))) z = (x j).val i := by
  let V (j : ι) := Q j ⊓ A.U i
  have hv : iSup Q ⊓ A.U i ≤ iSup V := by
    unfold V
    rw [← iSup_inf_eq]
  refine vec_glue _ hv (fun j ↦ (x j).val i) ?_
  intro j k
  have h := congrArg (fun z : A.tuples (Q j ⊓ Q k) ↦ z.val i) (hx j k)
  have hh : V j ⊓ V k ≤ (Q j ⊓ Q k) ⊓ A.U i :=
    le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)
  have e := congrArg (resVec hh) h
  change resVec hh (resVec _ ((x j).val i)) = resVec hh (resVec _ ((x k).val i)) at e
  rw [resVec_comp,resVec_comp] at e
  exact e

end Cocycle

end ANNS.ChapterII.Ringed.RankDescent
