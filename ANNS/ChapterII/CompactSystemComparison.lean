module

public import ANNS.ChapterII.CompactSectionsSequence

/-! # ANNS II.3.72. Identification of the direct system with the restriction maps of II.3.61 -/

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

variable (F : SheafOfModules.{u} R) (n : ℕ)

abbrev terms := (system R (injectiveResolution F).cocomplex).homology n

def identify (C : Compacts X) :
    (groups R (outside C) n).obj F ≅ (terms R F n).obj C :=
  comparison R (injectiveResolution F) (outside C) n ≪≫
    (stage R (injectiveResolution F).cocomplex C n).symm

theorem identify_map {C D : Compacts X} (i : C ⟶ D) :
    restrictH R F (reverse i) n ≫ (identify R F n D).hom =
      (identify R F n C).hom ≫ (terms R F n).map i := by
  let I := injectiveResolution F
  rw [← cancel_mono (stage R I.cocomplex D n).hom,Category.assoc,Category.assoc]
  unfold terms
  rw [transition]
  simp only [I,identify,restrictH,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id,Iso.inv_hom_id_assoc,Category.comp_id]

def cohomologyDiagram : Compacts X ⥤ AddCommGrpCat.{u} where
  obj C := (groups R (outside C) n).obj F
  map i := restrictH R F (reverse i) n
  map_id C := by
    rw [← cancel_mono (identify R F n C).hom,identify_map R F n (𝟙 C),(terms R F n).map_id,
      Category.comp_id,Category.id_comp]
  map_comp {C D E} i j := by
    rw [← cancel_mono (identify R F n E).hom,Category.assoc,identify_map R F n (i ≫ j),identify_map R F n j,
      ← Category.assoc,identify_map R F n i,(terms R F n).map_comp,Category.assoc]

def diagramIso : cohomologyDiagram R F n ≅ terms R F n :=
  NatIso.ofComponents (identify R F n) (fun i ↦ identify_map R F n i)

abbrev limitGroup := colimit (cohomologyDiagram R F n)

def comparisonEnd :
    limitGroup R F n ≅ (atEnd R (injectiveResolution F).cocomplex).homology n :=
  colim.mapIso (diagramIso R F n) ≪≫ commute R _ n

def restrictionAtInfinity : (groups R ⊤ n).obj F ⟶ limitGroup R F n :=
  (comparison R (injectiveResolution F) ⊤ n).hom ≫
    homologyMap (toEnd R (injectiveResolution F).cocomplex) n ≫ (comparisonEnd R F n).inv

end CompactSequence

end SheafModules

end ANNS.ChapterII
