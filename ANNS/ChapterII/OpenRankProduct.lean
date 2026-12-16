module

public import ANNS.ChapterII.OpenRankFull

/-! # ANNS II.3.103. Products of module sheaves on sections, including the projection formula. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.OpenRank

open SheafModules.CompactMV.Intrinsic (ambient inc onRing)
open Modules hiding ambient inc
open Descent Descent.Frame RankDescent
universe u
variable {X : RingedSpace.{u}} {W U T D : Opens X}
    {G : (TopCat.of W).Sheaf CommRingCat.{u}}
    {M N : Modules.Mod X} {r s : ℕ}

variable {ι : Type u} (F : ι → Modules.Mod X)

def productSections (T : Opens X) :
    sec (∏ᶜ F) T ≃ₗ[R X T] (∀ i, sec (F i) T) :=
  let J := SheafOfModules.evaluation.{u} (ring X) (op T)
  (PreservesProduct.iso J F ≪≫ ModuleCat.piIsoPi (fun i ↦ J.obj (F i))).toLinearEquiv

theorem productSections_apply (a : sec (∏ᶜ F) T) (i : ι) :
    productSections F T a i = (Pi.π F i).val.app (op T) a := by
  let J := SheafOfModules.evaluation.{u} (ring X) (op T)
  let Y := fun j ↦ J.obj (F j)
  have hh : (PreservesProduct.iso J F).hom ≫ (ModuleCat.piIsoPi Y).hom ≫
      ModuleCat.ofHom (LinearMap.proj i : (∀ j : ι, Y j) →ₗ[R X T] Y i) =
      J.map (Pi.π F i) := by
    erw [ModuleCat.piIsoPi_hom_ker_subtype,PreservesProduct.iso_hom,piComparison_comp_π]
  exact ConcreteCategory.congr_hom hh a

theorem projected_bijective (i : ι) (h : ∀ j, i ≠ j → Subsingleton (sec (F j) T)) :
    Function.Bijective ((Pi.π F i).val.app (op T)) := by
  classical
  constructor
  · intro s t he
    apply (productSections F T).injective
    funext j
    by_cases hj : i = j
    · subst j
      rwa [productSections_apply,productSections_apply]
    exact (h j hj).elim _ _
  · intro a
    let b : ∀ j, sec (F j) T := fun j ↦ if hj : i = j then hj ▸ a else 0
    refine ⟨(productSections F T).symm b,?_⟩
    rw [← productSections_apply,LinearEquiv.apply_symm_apply]
    exact dite_eq_left rfl

end ANNS.ChapterII.Ringed.OpenRank
