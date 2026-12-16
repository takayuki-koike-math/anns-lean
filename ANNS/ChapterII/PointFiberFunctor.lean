module

public import ANNS.ChapterII.PointFiberLinear
public import ANNS.ChapterII.PointFiberRepresentable

/-! # ANNS II.3.98, II.3.107, II.3.110. The complex-linear fiber functor and its action on residue classes of germs. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PointFiber

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates PullbackStalk
open Origin (C onePoint)
open scoped TensorProduct
variable {S : LocRingSpC} (f : C.object ⟶ S)

variable (y : S.space) {M N P : Modules.Mod S.space.toRingedSpace}

abbrev fiberModule (S : LocRingSpC) (y : S.space) (M : Modules.Mod S.space.toRingedSpace) :
    Module ℂ (fiber S y M) := onFiber (ofPoint y) M

attribute [local instance] fiberModule

def pointLinearMap (g : M ⟶ N) :
    letI := onPoint f M
    letI := onPoint f N
    sec ((inverse (objRing f)).obj M) ⊤ →ₗ[ℂ] sec ((inverse (objRing f)).obj N) ⊤ :=
  letI := onPoint f M
  letI := onPoint f N
  { toFun := ((inverse (objRing f)).map g).val.app (op ⊤)
    map_add' := map_add _
    map_smul' := fun c z ↦ map_smul (((inverse (objRing f)).map g).val.app (op ⊤)).hom
      (show R C.object.space.toRingedSpace ⊤ from C.scalar c) z }

def fiberMap (g : M ⟶ N) : fiber S y M →ₗ[ℂ] fiber S y N :=
  letI := onPoint (ofPoint y) M
  letI := onPoint (ofPoint y) N
  ((fiberLinearEquiv (ofPoint y) N).symm.toLinearMap.comp (pointLinearMap (ofPoint y) g)).comp
    (fiberLinearEquiv (ofPoint y) M).toLinearMap

theorem fiberMap_mk (g : M ⟶ N) (a : stalk M y) :
    fiberMap y g (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (TensorStalk.pointMap y g a) :=
  ((fiberEquiv (ofPoint y) N).symm_apply_eq.mpr (fiberEquiv_natural (ofPoint y) M g a).symm)

theorem fiberMap_germ (g : M ⟶ N) {U : Opens S.space} (h : y ∈ U) (a : sec M U) :
    fiberMap y g (Submodule.Quotient.mk (germ M h a)) =
      Submodule.Quotient.mk (germ N h (g.val.app (op U) a)) := by
  rw [fiberMap_mk,TensorStalk.pointMap_germ]

def functor : Modules.Mod S.space.toRingedSpace ⥤ ModuleCat ℂ where
  obj M := ModuleCat.of ℂ (fiber S y M)
  map g := ModuleCat.ofHom (fiberMap y g)
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ (show fiber S y M from z)
    rw [ModuleCat.hom_ofHom,fiberMap_mk,TensorStalk.pointMap_id]
    rfl
  map_comp {M N P} g k := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ (show fiber S y M from z)
    rw [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_ofHom,ModuleCat.hom_ofHom,
      ModuleCat.hom_ofHom,fiberMap_mk,fiberMap_mk,fiberMap_mk,TensorStalk.pointMap_comp]

end ANNS.ChapterII.Ringed.PointFiber
