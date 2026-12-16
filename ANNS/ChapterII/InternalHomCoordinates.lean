module

public import ANNS.ChapterII.InternalHomCharts

/-! # ANNS II.3.103, II.3.108. Promote section coordinates to a trivialization over the localized site. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.InternalHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}

open Twist.LocalCoordinates
variable {I : Type u}

open SheafOfModules
namespace Chart
variable (e : Chart M U I) [Finite I]
abbrev evalOver (V : (Over U)ᵒᵖ) :=
  SheafOfModules.evaluation.{u} ((ring X).over U) V

def piCoordinates (I : Type u) [Finite I] (V : (Over U)ᵒᵖ) :
    (evalOver V).obj (∏ᶜ (copies U I)) ≃ₗ[R X V.unop.left] (I → R X V.unop.left) :=
  let G := evalOver V
  let F := copies U I
  (PreservesProduct.iso G F ≪≫ ModuleCat.piIsoPi (fun i ↦ G.obj (F i))).toLinearEquiv

theorem piCoordinates_apply (V : (Over U)ᵒᵖ)
    (s : (evalOver V).obj (∏ᶜ (copies U I))) (j : I) :
    piCoordinates I V s j = (Pi.π (copies U I) j).val.app V s := by
  let G := evalOver V
  let F := copies U I
  let Y := fun i ↦ G.obj (F i)
  have h : (PreservesProduct.iso G F).hom ≫ (ModuleCat.piIsoPi Y).hom ≫
      ModuleCat.ofHom (LinearMap.proj j : (∀ i : I, Y i) →ₗ[R X V.unop.left] Y j) =
      G.map (Pi.π F j) := by
    erw [ModuleCat.piIsoPi_hom_ker_subtype,PreservesProduct.iso_hom,piComparison_comp_π]
  exact ConcreteCategory.congr_hom h s

def toPi (V : (Over U)ᵒᵖ) :
    (M.over U).val.obj V ≅ (∏ᶜ (copies U I)).val.obj V :=
  ((e.coord V.unop.hom.le).trans (piCoordinates I V).symm).toModuleIso

theorem toPi_apply (V : (Over U)ᵒᵖ) (s : (M.over U).val.obj V) (j : I) :
    (Pi.π (copies U I) j).val.app V ((e.toPi V).hom s) = e.coord V.unop.hom.le s j := by
  rw [← piCoordinates_apply]
  exact congrFun ((piCoordinates I V).apply_symm_apply (e.coord V.unop.hom.le s)) j

def trivialization : Trivialization M U I := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk e.toPi ?_)
  intro B D f
  ext x
  apply (piCoordinates I D).injective
  funext j
  rw [piCoordinates_apply,piCoordinates_apply]
  change (Pi.π (copies U I) j).val.app D ((e.toPi D).hom ((M.over U).val.map f x)) =
    (Pi.π (copies U I) j).val.app D ((∏ᶜ (copies U I)).val.map f ((e.toPi B).hom x))
  rw [toPi_apply,PresheafOfModules.naturality_apply,toPi_apply]
  exact e.res B.unop.hom.le f.unop.left.le x j

end Chart

end ANNS.ChapterII.Ringed.InternalHom
