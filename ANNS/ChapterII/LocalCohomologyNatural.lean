module

public import ANNS.ChapterII.LocalCohomologySequence

/-! # ANNS II.3.71. Naturality in the coefficient sheaf -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace LocalSequence

open MayerVietoris HomologicalComplex

variable (U : Opens X) {F G : SheafOfModules.{u} R} (f : F ⟶ G)

theorem compare_lift (S : Supports X) (q : ℕ) :
    (supportGroups R S q).map f ≫ (compare R S (injectiveResolution G) q).hom =
      (compare R S (injectiveResolution F) q).hom ≫
        homologyMap (((supportedAb R S).mapHomologicalComplex _).map (liftMap R f)) q :=
  compare_natural R S _ _ f _ (InjectiveResolution.desc_commutes_zero f _ _) q

theorem forget_natural (S : Supports X) (q : ℕ) :
    (supportGroups R S q).map f ≫ forgetSupport R G S q =
      forgetSupport R F S q ≫ (groups R ⊤ q).map f := by
  have eq := congrArg (fun g ↦ homologyMap g q)
    (((inclusion R S).mapHomologicalComplex _).naturality (liftMap R f))
  rw [homologyMap_comp,homologyMap_comp] at eq
  rw [← cancel_mono (comparison R (injectiveResolution G) ⊤ q).hom,Category.assoc,
    Category.assoc,natural_iso]
  simp only [forgetSupport,Category.assoc,Iso.inv_hom_id,Iso.inv_hom_id_assoc,Category.comp_id]
  rw [← Category.assoc,compare_lift,Category.assoc]
  exact congrArg (fun g ↦ (compare R S (injectiveResolution F) q).hom ≫ g) eq

theorem proposition_3_71_natural (q : ℕ) :
    δ R U F q ≫ (supportGroups R (off U) (q+1)).map f =
      (groups R U q).map f ≫ δ R U G q := by
  have eq := HomologySequence.δ_naturality
    (seqMap R (injectiveResolution F) (injectiveResolution G) U (liftMap R f))
    (exact_on_injectives R U F) (exact_on_injectives R U G) q (q+1) rfl
  rw [← cancel_mono (compare R (off U) (injectiveResolution G) (q+1)).hom,
    Category.assoc,compare_lift,← Category.assoc,cmp₃,Category.assoc,Category.assoc,cmp₃,
    ← Category.assoc ((groups R U q).map f),natural_iso,Category.assoc]
  exact congrArg (fun g ↦ (comparison R (injectiveResolution F) U q).hom ≫ g) eq

end LocalSequence

end SheafModules

end ANNS.ChapterII
