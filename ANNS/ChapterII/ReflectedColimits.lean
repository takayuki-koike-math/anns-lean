module

public import ANNS.ChapterII.SheafModuleColimits

/-! # ANNS II.3.60 and II.3.103. Descend preservation of colimits to a reflective subcategory. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules

/- The reduction through sheafification is the one in SheafModuleColimits.
   We isolate a category-theoretic lemma for arbitrary diagram shapes and
   apply it also on slices of the original site. -/

universe v w u u' u''

theorem colimits_of_section {C : Type u} {D : Type u'} {E : Type u''}
    [Category C] [Category D] [Category E]
    (L : C ⥤ D) (G : D ⥤ C) (F : D ⥤ E) (e : G ⋙ L ≅ 𝟭 D)
    (I : Type w) [Category.{v} I] [HasColimitsOfShape I C]
    [PreservesColimitsOfShape I L] [PreservesColimitsOfShape I (L ⋙ F)] :
    PreservesColimitsOfShape I F where
  preservesColimit {K} := by
    let t : (K ⋙ G) ⋙ L ≅ K := CategoryTheory.Functor.associator K G L ≪≫
      CategoryTheory.Functor.isoWhiskerLeft K e ≪≫ CategoryTheory.Functor.rightUnitor K
    have : PreservesColimit ((K ⋙ G) ⋙ L) F := by
      apply preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves L (colimit.isColimit (K ⋙ G)))
      exact isColimitOfPreserves (L ⋙ F) (colimit.isColimit (K ⋙ G))
    exact preservesColimit_of_iso_diagram F t

theorem module_colimits {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (O : Sheaf J RingCat.{u}) :
    PreservesColimits (SheafOfModules.toSheaf.{u} O) := by
  let L := PresheafOfModules.sheafification (𝟙 O.obj)
  let a := PresheafOfModules.sheafificationAdjunction (𝟙 O.obj)
  have : PreservesColimits L := a.leftAdjoint_preservesColimits
  have : PreservesColimits (presheafToSheaf J AddCommGrpCat.{u}) :=
    (sheafificationAdjunction J AddCommGrpCat.{u}).leftAdjoint_preservesColimits
  have : PreservesColimits (L ⋙ SheafOfModules.toSheaf O) :=
    preservesColimits_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 O.obj)).symm
  constructor
  intro I _
  exact colimits_of_section L (SheafOfModules.forget O ⋙ PresheafOfModules.restrictScalars (𝟙 O.obj))
    (SheafOfModules.toSheaf O) (asIso a.counit) I

end ANNS.ChapterII.SheafModules
