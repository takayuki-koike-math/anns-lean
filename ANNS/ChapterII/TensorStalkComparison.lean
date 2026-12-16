module

public import ANNS.ChapterII.TensorStalkBilinear

/-! # ANNS after II.3.104, Stacks 01CB. The canonical isomorphism over the stalk ring, without flatness or finiteness. -/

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

theorem left (v : target M N x) : compare M N x (fromTensor M N x v) = v := by
  induction v using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨U,hu,s,t,rfl,rfl⟩ := two a b
    rw [fromTensor_pure,compare_pure]
  | add a b ha hb => rw [map_add,map_add,ha,hb]

theorem right_local (hu : x ∈ U) (z : sec M U ⊗[R X U] sec N U) :
    fromTensor M N x (tensorGerm M N hu z) =
      germ ((Modules.tensor N).obj M) hu (toTensor M N U z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => exact fromTensor_pure hu a b
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]

theorem right (z : stalk ((Modules.tensor N).obj M) x) :
    fromTensor M N x (compare M N x z) = z := by
  obtain ⟨U,_,hu,v,rfl⟩ := pre_representative (A := raw M N) z (show x ∈ (⊤ : Opens X) from trivial)
  exact (congrArg (fromTensor M N x) (compare_germ (M := M) (N := N) hu v)).trans
    (right_local hu v)

/-- The stalk of the sheafified tensor over any ringed space. -/
def tensorEquiv (M N : Modules.Mod X) (x : X) :
    stalk ((Modules.tensor N).obj M) x ≃ₗ[X.presheaf.stalk x]
      stalk M x ⊗[X.presheaf.stalk x] stalk N x where
  toFun := compare M N x
  invFun := fromTensor M N x
  left_inv := right
  right_inv := left
  map_add' := map_add _
  map_smul' := by
    intro r z
    apply (Function.LeftInverse.injective (show Function.LeftInverse (compare M N x)
      (fromTensor M N x) from left))
    change fromTensor M N x (compare M N x (r • z)) = fromTensor M N x (r • compare M N x z)
    rw [right,map_smul,right]

theorem tensorEquiv_germ (hu : x ∈ U) (z : sec M U ⊗[R X U] sec N U) :
    tensorEquiv M N x (germ _ hu (toTensor M N U z)) = tensorGerm M N hu z :=
  compare_germ hu z

theorem tensorEquiv_pure (hu : x ∈ U) (a : sec M U) (b : sec N U) :
    tensorEquiv M N x (germ _ hu (pureTensor a b)) =
      germ M hu a ⊗ₜ[X.presheaf.stalk x] germ N hu b := compare_pure hu a b

theorem tensorEquiv_symm_pure (hu : x ∈ U) (a : sec M U) (b : sec N U) :
    (tensorEquiv M N x).symm (germ M hu a ⊗ₜ[X.presheaf.stalk x] germ N hu b) =
      germ _ hu (pureTensor a b) := fromTensor_pure hu a b

end ANNS.ChapterII.Ringed.TensorStalk
