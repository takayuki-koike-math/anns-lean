module

public import ANNS.ChapterII.AbelianSupportsForget

/-! # ANNS II.3.66, II.3.69–73. Change to the geometric abelian sheaf and compare with Ext. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.AbelianSupports

universe u
open FunctionRegularity ConstantRing
open OrderedCech (AbSheaf)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69 OrderedCech.Comparison.enough
variable {X : TopCat.{u}} (Φ : Supports X)
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {F G : AbSheaf X}

variable {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (M : SheafOfModules.{u} R) (e : (toTopSheaf R).obj M ≅ F)

def via (q : ℕ) : (cohomologyWithSupports R Φ q).obj M ≃+ (H Φ q).obj F :=
  let i := (supported_comparison Φ R q).app M ≪≫ (H Φ q).mapIso e
  AddEquiv.ofBijective i.hom.hom ((ConcreteCategory.isIso_iff_bijective i.hom).mp inferInstance)

theorem via_apply (q : ℕ) (x : (cohomologyWithSupports R Φ q).obj M) :
    via Φ M e q x = (H Φ q).map e.hom ((supported_comparison Φ R q).hom.app M x) := rfl

theorem via_discard (q : ℕ) (x : (cohomologyWithSupports R Φ q).obj M) :
    (discardExt Φ q).app F (via Φ M e q x) =
      Underlying.via M e q ((discardH R Φ q).app M x) := by
  rw [via_apply,← ConcreteCategory.comp_apply,(discardExt Φ q).naturality,
    ConcreteCategory.comp_apply,ext_forget,Underlying.via_apply]
  rfl

variable (N : SheafOfModules.{u} R) (d : (toTopSheaf R).obj N ≅ G)

theorem via_natural (u : M ⟶ N) (v : F ⟶ G)
    (h : e.hom ≫ v = (toTopSheaf R).map u ≫ d.hom) (q : ℕ)
    (x : (cohomologyWithSupports R Φ q).obj M) :
    (H Φ q).map v (via Φ M e q x) =
      via Φ N d q ((cohomologyWithSupports R Φ q).map u x) := by
  have k := ConcreteCategory.congr_hom ((supported_comparison Φ R q).hom.naturality u) x
  rw [via_apply,via_apply,← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,h,
    CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]
  exact congrArg ((H Φ q).map d.hom) k.symm

end ANNS.ChapterII.SheafModules.AbelianSupports
