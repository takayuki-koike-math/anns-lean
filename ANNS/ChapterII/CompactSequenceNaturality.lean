module

public import ANNS.ChapterII.CompactSystemRestriction
public import ANNS.ChapterII.CompactLongExact

/-! # ANNS II.3.72. Naturality of all maps, including the direct limit -/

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

variable {F G : SheafOfModules.{u} R} (f : F ⟶ G) (n : ℕ)

def diagramMap : cohomologyDiagram R F n ⟶ cohomologyDiagram R G n where
  app C := (groups R (outside C) n).map f
  naturality := fun _ _ i ↦ (restrict_natural R f (reverse i) n).symm

def limitMap : limitGroup R F n ⟶ limitGroup R G n :=
  colim.map (diagramMap R f n)

theorem restriction_natural :
    (groups R ⊤ n).map f ≫ restrictionAtInfinity R G n =
      restrictionAtInfinity R F n ≫ limitMap R f n := by
  rw [restriction_eq R ⊥ G n,restriction_eq R ⊥ F n,Category.assoc,limitMap,
    colimit.ι_map,← Category.assoc,restrict_natural,Category.assoc]
  rfl

theorem leg_natural {K L : CochainComplex (SheafOfModules.{u} R) ℕ} (φ : K ⟶ L)
    (C : Compacts X) :
    Hmap R φ (outside C) n ≫ homologyMap (fromStage R L C) n =
      homologyMap (fromStage R K C) n ≫ homologyMap (endMap R φ) n := by
  unfold Hmap
  rw [← homologyMap_comp,← homologyMap_comp]
  exact congrArg (fun k ↦ homologyMap k n)
    (((leg C).mapHomologicalComplex _).naturality (systemMap R φ))

theorem compare_limit :
    limitMap R f n ≫ (comparisonEnd R G n).hom =
      (comparisonEnd R F n).hom ≫ homologyMap (endMap R (liftMap R f)) n := by
  apply colimit.hom_ext
  intro C
  rw [← Category.assoc,limitMap,colimit.ι_map,Category.assoc,leg_comparison,
    ← Category.assoc (colimit.ι _ _),leg_comparison,Category.assoc,← leg_natural]
  change (groups R (outside C) n).map f ≫ _ = _
  rw [← Category.assoc,natural_iso,Category.assoc]

theorem proposition_3_72_natural :
    δ R F n ≫ (LocalSequence.supportGroups R (Supports.compact X) (n+1)).map f =
      limitMap R f n ≫ δ R G n := by
  have eq := HomologySequence.δ_naturality (seqMap R (liftMap R f))
    (exact_on_injectives R F) (exact_on_injectives R G) n (n+1) rfl
  rw [← cancel_mono (LocalSequence.compare R (Supports.compact X) (injectiveResolution G) (n+1)).hom,
    Category.assoc,LocalSequence.compare_lift,← Category.assoc,cmp₃,Category.assoc,Category.assoc,cmp₃,
    ← Category.assoc (limitMap R f n),compare_limit,Category.assoc]
  exact congrArg (fun g ↦ (comparisonEnd R F n).hom ≫ g) eq

end CompactSequence

end SheafModules

end ANNS.ChapterII
