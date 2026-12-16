module

public import ANNS.ChapterII.TensorStalkAdditive

/-! # ANNS after II.3.104, Stacks 01CB. The map from a tensor on a neighborhood to the tensor of the two germs. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.TensorStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P Q : Modules.Mod X} {x : X}

abbrev raw (M N : Modules.Mod X) := (underlying X).obj M ⊗ (underlying X).obj N
abbrev target (M N : Modules.Mod X) (x : X) :=
  stalk M x ⊗[X.presheaf.stalk x] stalk N x

def tensorGerm (M N : Modules.Mod X) (hu : x ∈ U) :
    sec M U ⊗[R X U] sec N U →+ target M N x := by
  letI : Module (R X U) (target M N x) := Module.compHom _ (germR hu)
  let f : sec M U →ₗ[R X U] sec N U →ₗ[R X U] target M N x := {
    toFun a := {
      toFun b := germ M hu a ⊗ₜ[X.presheaf.stalk x] germ N hu b
      map_add' b c := by rw [map_add,TensorProduct.tmul_add]
      map_smul' r b := by
        change _ = germR hu r • (germ M hu a ⊗ₜ[X.presheaf.stalk x] germ N hu b)
        rw [germ_smul,TensorProduct.tmul_smul] }
    map_add' a c := by
      apply LinearMap.ext
      intro b
      change germ M hu (a+c) ⊗ₜ[X.presheaf.stalk x] germ N hu b = _
      rw [map_add,TensorProduct.add_tmul]
      rfl
    map_smul' r a := by
      apply LinearMap.ext
      intro b
      change germ M hu (r • a) ⊗ₜ[X.presheaf.stalk x] germ N hu b =
        germR hu r • (germ M hu a ⊗ₜ[X.presheaf.stalk x] germ N hu b)
      rw [germ_smul,TensorProduct.smul_tmul'] }
  exact (TensorProduct.lift f).toAddMonoidHom

theorem tensorGerm_tmul (hu : x ∈ U) (a : sec M U) (b : sec N U) :
    tensorGerm M N hu (a ⊗ₜ[R X U] b) =
      germ M hu a ⊗ₜ[X.presheaf.stalk x] germ N hu b := rfl

theorem tensorGerm_res (h : T ≤ U) (ht : x ∈ T) (z : sec M U ⊗[R X U] sec N U) :
    tensorGerm M N ht (preRes (A := raw M N) h z) = tensorGerm M N (h ht) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    change tensorGerm M N ht (resM h a ⊗ₜ[R X T] resM h b) = _
    rw [tensorGerm_tmul,tensorGerm_tmul,germ_res,germ_res]
  | add a b ha hb =>
    have he : preRes (A := raw M N) h (a+b) =
        preRes h (A := raw M N) a + preRes h (A := raw M N) b :=
      map_add ((raw M N).map (homOfLE h).op).hom a b
    rw [he,map_add,map_add,ha,hb]

def rule (M N : Modules.Mod X) (x : X) : AdditiveRule (raw M N) x (target M N x) where
  val hu := tensorGerm M N hu
  res h ht z := tensorGerm_res h ht z

def compare (M N : Modules.Mod X) (x : X) :
    stalk ((Modules.tensor N).obj M) x →+ target M N x := (rule M N x).descend

theorem compare_germ (hu : x ∈ U) (z : sec M U ⊗[R X U] sec N U) :
    compare M N x (germ ((Modules.tensor N).obj M) hu (toTensor M N U z)) = tensorGerm M N hu z :=
  (rule M N x).descend_germ hu z

theorem compare_pure (hu : x ∈ U) (a : sec M U) (b : sec N U) :
    compare M N x (germ ((Modules.tensor N).obj M) hu (pureTensor a b)) =
      germ M hu a ⊗ₜ[X.presheaf.stalk x] germ N hu b :=
  (compare_germ hu _).trans (tensorGerm_tmul hu a b)

end ANNS.ChapterII.Ringed.TensorStalk
