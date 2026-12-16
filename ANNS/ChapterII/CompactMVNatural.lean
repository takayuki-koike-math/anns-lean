module

public import ANNS.ChapterII.CompactMVSheaf

/-! # ANNS II.3.74. Naturality of the compactly supported sequence -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace CompactMV

open HomologicalComplex
open MayerVietoris (signed signed_map signed_shortExact_of_pair resolution_flabby liftMap)

variable [T2Space X] {U V W : Opens X}

variable {F G : SheafOfModules.{u} R} (f : F ⟶ G)

theorem natural_iso (U : Opens X) (q : ℕ) :
    (groups R U q).map f ≫ (comparison R (injectiveResolution G) U q).hom =
      (comparison R (injectiveResolution F) U q).hom ≫ Hmap R (liftMap R f) U q :=
  LocalSequence.compare_lift R f (withinOpen U) q

theorem extend_natural (i : U ≤ V) (q : ℕ) :
    (groups R U q).map f ≫ extendH R G i q = extendH R F i q ≫ (groups R V q).map f := by
  rw [← cancel_mono (comparison R (injectiveResolution G) V q).hom,Category.assoc,
    Category.assoc,natural_iso]
  simp only [extendH,Category.assoc,Iso.inv_hom_id,Iso.inv_hom_id_assoc,Category.comp_id]
  rw [← Category.assoc,natural_iso,Category.assoc,Hextension_natural]

theorem proposition_3_74_natural [LocallyCompactSpace X] (h : U ⊔ V = ⊤) (q : ℕ) :
    boundary R F h q ≫ (groups R (U ⊓ V) (q+1)).map f =
      (groups R ⊤ q).map f ≫ boundary R G h q := by
  rw [← cancel_mono (comparison R (injectiveResolution G) (U ⊓ V) (q+1)).hom,
    Category.assoc, natural_iso, ← Category.assoc,compareBoundary, Category.assoc,
    connecting_natural R _ h _ (resolution_flabby R (injectiveResolution G)),
    Category.assoc,compareBoundary,← Category.assoc,← natural_iso,Category.assoc]

theorem pair_natural (U V : Opens X) (q : ℕ) :
    left R F U V q ≫ biprod.map ((groups R U q).map f) ((groups R V q).map f) =
      (groups R (U ⊓ V) q).map f ≫ left R G U V q := by
  apply biprod.hom_ext <;> simp [left]
  · exact (extend_natural R f (inf_le_left : U ⊓ V ≤ U) q).symm
  · exact (extend_natural R f (inf_le_right : U ⊓ V ≤ V) q).symm

theorem difference_natural (U V : Opens X) (q : ℕ) :
    right R F U V q ≫ (groups R ⊤ q).map f =
      biprod.map ((groups R U q).map f) ((groups R V q).map f) ≫ right R G U V q := by
  apply biprod.hom_ext' <;> simp [right]
  · exact (extend_natural R f (le_top : U ≤ ⊤) q).symm
  · exact (extend_natural R f (le_top : V ≤ ⊤) q).symm

end CompactMV

end SheafModules

end ANNS.ChapterII
