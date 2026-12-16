module

public import ANNS.ChapterII.SheafMayerVietoris

/-! # ANNS II.3.67. Naturality in the module sheaf -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MayerVietoris
open SheafModules

open HomologicalComplex
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {U V : Opens X} {F G : SheafOfModules.{u} R} (f : F ⟶ G)

abbrev liftMap := InjectiveResolution.desc f (injectiveResolution G) (injectiveResolution F)

theorem natural_iso (U : Opens X) (q : ℕ) :
    (groups R U q).map f ≫ (comparison R (injectiveResolution G) U q).hom =
      (comparison R (injectiveResolution F) U q).hom ≫ Hmap R (liftMap R f) U q :=
  comparison_natural R _ _ f _ (InjectiveResolution.desc_commutes_zero f _ _) U q

theorem restrict_natural (i : V ≤ U) (q : ℕ) :
    (groups R U q).map f ≫ restrictH R G i q = restrictH R F i q ≫ (groups R V q).map f := by
  rw [← cancel_mono (comparison R (injectiveResolution G) V q).hom,Category.assoc,
    Category.assoc,natural_iso]
  simp only [restrictH,Category.assoc,Iso.inv_hom_id,Iso.inv_hom_id_assoc,Category.comp_id]
  rw [← Category.assoc,natural_iso,Category.assoc,Hres_natural]

theorem proposition_3_67_natural (h : U ⊔ V = ⊤) (q : ℕ) :
    boundary R F h q ≫ (groups R ⊤ (q+1)).map f =
      (groups R (U ⊓ V) q).map f ≫ boundary R G h q := by
  rw [← cancel_mono (comparison R (injectiveResolution G) ⊤ (q+1)).hom,
    Category.assoc, natural_iso, ← Category.assoc,compareBoundary, Category.assoc,
    connecting_natural R _ h _ (resolution_flabby R (injectiveResolution G)),
    Category.assoc,compareBoundary,← Category.assoc,← natural_iso,Category.assoc]

theorem pair_natural (U V : Opens X) (q : ℕ) :
    left R F U V q ≫ biprod.map ((groups R U q).map f) ((groups R V q).map f) =
      (groups R ⊤ q).map f ≫ left R G U V q := by
  apply biprod.hom_ext <;> simp [left]
  · exact (restrict_natural R f (le_top : U ≤ ⊤) q).symm
  · exact (restrict_natural R f (le_top : V ≤ ⊤) q).symm

theorem difference_natural (U V : Opens X) (q : ℕ) :
    right R F U V q ≫ (groups R (U ⊓ V) q).map f =
      biprod.map ((groups R U q).map f) ((groups R V q).map f) ≫ right R G U V q := by
  apply biprod.hom_ext' <;> simp [right]
  · exact (restrict_natural R f (inf_le_left : U ⊓ V ≤ U) q).symm
  · exact (restrict_natural R f (inf_le_right : U ⊓ V ≤ V) q).symm

end MayerVietoris

end ANNS.ChapterII
