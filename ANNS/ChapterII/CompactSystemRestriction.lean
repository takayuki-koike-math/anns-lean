module

public import ANNS.ChapterII.CompactSystemComparison

/-! # ANNS II.3.72. Compatibility with every ordinary restriction to a complement -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace CompactSequence

open MayerVietoris HomologicalComplex

variable [T2Space X]

def leg (C : Compacts X) :
    (evaluation (Compacts X) AddCommGrpCat.{u}).obj C ⟶ colim where
  app D := colimit.ι D C
  naturality := fun _ _ f ↦ (colimit.ι_map f C).symm

variable (K : CochainComplex (SheafOfModules.{u} R) ℕ) (C : Compacts X)

def fromStage : onOpen R K (outside C) ⟶ atEnd R K :=
  ((leg C).mapHomologicalComplex _).app (system R K)

theorem toEnd_eq : toEnd R K =
    restrictComplex R K (le_top : outside C ≤ ⊤) ≫ fromStage R K C := by
  ext n : 1
  exact germ_eq R (K.X n) C

theorem leg_homology (n : ℕ) :
    colimit.ι ((system R K).homology n) C ≫ (commute R K n).hom =
      (stage R K C n).hom ≫ homologyMap (fromStage R K C) n := by
  apply (cancel_mono (commute R K n).inv).mp
  rw [Category.assoc,Iso.hom_inv_id,Category.comp_id,Category.assoc]
  exact NatTrans.app_homology (leg C) ((system R K).sc n)

variable (F : SheafOfModules.{u} R) (n : ℕ)

theorem leg_comparison :
    colimit.ι (cohomologyDiagram R F n) C ≫ (comparisonEnd R F n).hom =
      (comparison R (injectiveResolution F) (outside C) n).hom ≫
        homologyMap (fromStage R (injectiveResolution F).cocomplex C) n := by
  rw [comparisonEnd,Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,
    ← Category.assoc,colimit.ι_map,Category.assoc]
  change (identify R F n C).hom ≫ colimit.ι ((system R (injectiveResolution F).cocomplex).homology n) C ≫
    (commute R _ n).hom = _
  rw [leg_homology]
  simp [identify]

theorem restriction_eq :
    restrictionAtInfinity R F n = restrictH R F (le_top : outside C ≤ ⊤) n ≫
      colimit.ι (cohomologyDiagram R F n) C := by
  apply (cancel_mono (comparisonEnd R F n).hom).mp
  rw [Category.assoc,leg_comparison]
  simp only [restrictionAtInfinity,restrictH,toEnd_eq R _ C,homologyMap_comp,Category.assoc,
    Iso.inv_hom_id,Iso.inv_hom_id_assoc,Category.comp_id]

end CompactSequence

end SheafModules

end ANNS.ChapterII
