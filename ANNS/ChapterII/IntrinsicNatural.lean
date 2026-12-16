module

public import ANNS.ChapterII.IntrinsicSequence

/-! # ANNS II.3.74. Naturality of all three maps, including the connecting map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.CompactMV.Intrinsic

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open MayerVietoris (res underlying)
open HomologicalComplex
variable [T2Space X]

variable (F : SheafOfModules.{u} R) {U V T : Opens X}

variable {F} {G : SheafOfModules.{u} R} (f : F ⟶ G)

theorem diagonal_natural (U V : Opens X) (q : ℕ) :
    diagonal R F U V q ≫ biprod.map ((localGroups R U q).map f) ((localGroups R V q).map f) =
      (localGroups R (U ⊓ V) q).map f ≫ diagonal R G U V q := by
  apply biprod.hom_ext <;> simp [diagonal]
  · exact (extend_natural R f (inf_le_left : U ⊓ V ≤ U) q).symm
  · exact (extend_natural R f (inf_le_right : U ⊓ V ≤ V) q).symm

theorem subtract_natural (U V : Opens X) (q : ℕ) :
    subtract R F U V q ≫ (whole R q).map f =
      biprod.map ((localGroups R U q).map f) ((localGroups R V q).map f) ≫ subtract R G U V q := by
  apply biprod.hom_ext' <;> simp [subtract]
  · exact (toAmbient_natural R f U q).symm
  · exact (toAmbient_natural R f V q).symm

theorem connecting_natural [LocallyCompactSpace X] (h : U ⊔ V = ⊤) (q : ℕ) :
    connecting R F h q ≫ (localGroups R (U ⊓ V) (q+1)).map f =
      (whole R q).map f ≫ connecting R G h q := by
  simp only [connecting,Category.assoc,← compare_natural]
  rw [← Category.assoc ((whole R q).map f),(wholeIso R q).inv.naturality,Category.assoc,
    ← Category.assoc (boundary R F h q),proposition_3_74_natural,Category.assoc]

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
