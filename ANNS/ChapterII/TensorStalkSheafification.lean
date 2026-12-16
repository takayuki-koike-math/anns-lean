module

public import ANNS.ChapterII.RankDescentTensorSection
public import ANNS.ChapterII.RingedRankBasis
public import ANNS.ChapterII.RingedInverseImage

/-! # ANNS after II.3.104, Stacks 01CB. The actual adjunction unit on a presheaf of modules induces the stalk isomorphism. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.TensorStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P Q : Modules.Mod X} {x : X}

variable {A : pre X}

abbrev groups (A : pre X) : X.carrier.Presheaf AddCommGrpCat.{u} := A.presheaf
abbrev preStalk (A : pre X) (x : X) := (groups A).stalk x
abbrev preSec (A : pre X) (U : Opens X) := A.obj (op U)
abbrev preGerm (A : pre X) (hx : x ∈ U) : preSec A U →+ preStalk A x :=
  ((groups A).germ U x hx).hom

abbrev preRes (h : T ≤ U) (a : preSec A U) : preSec A T := A.map (homOfLE h).op a

theorem preGerm_res (h : T ≤ U) (ht : x ∈ T) (a : preSec A U) :
    preGerm A ht (preRes h a) = preGerm A (h ht) a :=
  (groups A).germ_res_apply (homOfLE h) x ht a

abbrev unitMap (A : pre X) : groups A ⟶ groups ((underlying X).obj ((sheafify X).obj A)) :=
  (PresheafOfModules.toPresheaf (ring X).obj).map ((Twist.adj X).unit.app A)

def sheafification (A : pre X) (x : X) :
    preStalk A x ≅ stalk ((sheafify X).obj A) x := by
  let G := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (X := X.carrier) x
  have : IsIso (G.map (unitMap A)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ (groups A)
  exact asIso (G.map (unitMap A))

theorem sheafification_germ (hx : x ∈ U) (a : preSec A U) :
    (sheafification A x).hom (preGerm A hx a) =
      germ ((sheafify X).obj A) hx (((Twist.adj X).unit.app A).app (op U) a) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx (unitMap A) a

theorem pre_representative (z : stalk ((sheafify X).obj A) x) (hx : x ∈ U) :
    ∃ T ≤ U, ∃ (ht : x ∈ T) (a : preSec A T),
      germ ((sheafify X).obj A) ht (((Twist.adj X).unit.app A).app (op T) a) = z := by
  obtain ⟨T,k,ht,a,ha⟩ := (groups A).exists_le_germ_eq ((sheafification A x).inv z) hx
  exact ⟨T,k,ht,a,(sheafification_germ ht a).symm.trans
    ((congrArg (sheafification A x).hom ha).trans (ConcreteCategory.congr_hom
      (sheafification A x).inv_hom_id z))⟩

end ANNS.ChapterII.Ringed.TensorStalk
