module

public import ANNS.ChapterII.DirectFineComparison
public import ANNS.ChapterII.AcyclicNaturality

/-! # ANNS II.3.102. Naturality of cohomology on open subspaces -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.Modules

universe u
open SheafModules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {X : RingedSpace.{u}} (W : Opens X)

theorem cohomology_on_open_natural {A B : Mod X} (I : InjectiveResolution A)
    (J : InjectiveResolution B) (g : A ⟶ B) (n : ℕ) :
    (sheafCohomology X (ring X) ((ambient W).obj ⊤) n).map g ≫
      (cohomology_on_open W J n).hom =
    (cohomology_on_open W I n).hom ≫
      (sheafCohomology (TopCat.of W) (onRing W) ⊤ n).map ((onOpen W).map g) := by
  let φ := InjectiveResolution.desc g J I
  have hφ : I.ι.f 0 ≫ φ.f 0 = g ≫ J.ι.f 0 := InjectiveResolution.desc_commutes_zero g J I
  have h := definition_3_46_naturality (sections X ((ambient W).obj ⊤)) g I J φ hφ n
  have k := proposition_3_49_naturality (onSections W)
    (restricted_acyclic W I) (restricted_acyclic W J)
    (((onOpen W).mapHomologicalComplex _).map φ) ((onOpen W).map g)
    (by
      change (onOpen W).map _ ≫ (onOpen W).map (φ.f 0) = _
      rw [← (onOpen W).map_comp,hφ,(onOpen W).map_comp]) n
  let a := proposition_3_49 (onSections W) (restricted_acyclic W I) n
  let b := proposition_3_49 (onSections W) (restricted_acyclic W J) n
  let c := definition_3_46_resolution (sections X ((ambient W).obj ⊤)) I n
  let d := definition_3_46_resolution (sections X ((ambient W).obj ⊤)) J n
  change ((sections X ((ambient W).obj ⊤)).rightDerived n).map g ≫ (d.hom ≫ b.inv) =
      (c.hom ≫ a.inv) ≫ ((onSections W).rightDerived n).map ((onOpen W).map g)
  apply (cancel_mono b.hom).mp
  erw [Category.assoc,Category.assoc,b.inv_hom_id,Category.comp_id,Category.assoc,k,
    Category.assoc,a.inv_hom_id_assoc]
  exact h

def onOpenCohomologyIso (n : ℕ) :
    sheafCohomology X (ring X) ((ambient W).obj ⊤) n ≅
      onOpen W ⋙ sheafCohomology (TopCat.of W) (onRing W) ⊤ n :=
  NatIso.ofComponents (fun A ↦ cohomology_on_open W (injectiveResolution A) n)
    (fun {A B} g ↦ cohomology_on_open_natural W (injectiveResolution A)
      (injectiveResolution B) g n)

/-- In abelian groups the comparison needs no scalar transport. -/
def onOpenAbIso (n : ℕ) :
    sheafCohomology X (ring X) W n ⋙ forget₂ _ AddCommGrpCat ≅
      (onOpen W ⋙ sheafCohomology (TopCat.of W) (onRing W) ⊤ n) ⋙
        forget₂ _ AddCommGrpCat :=
  eqToIso (congrArg (fun V : Opens X ↦ sheafCohomology X (ring X) V n ⋙
    forget₂ _ AddCommGrpCat) (ambient_top W).symm) ≪≫
      CategoryTheory.Functor.isoWhiskerRight (onOpenCohomologyIso W n) (forget₂ _ _)

end ANNS.ChapterII.Ringed.Modules
