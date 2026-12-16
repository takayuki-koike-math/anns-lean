module

public import ANNS.ChapterII.RingedPair

/-! # II.3.104. The canonical map from the presheaf tensor product -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Framing
variable (c : Framing M) (e : Framing N)


open scoped TensorProduct
open MonoidalCategory

def pairLin (T : Opens X) : sec M T →ₗ[R X T] sec N T →ₗ[R X T] (prodAtlas c e).tuples T where
  toFun x := {
    toFun y := pairSec c e x y
    map_add' := by
      intro y z
      apply Subtype.ext
      funext i
      change localProd c e i inf_le_left inf_le_right x (y+z) =
        localProd c e i inf_le_left inf_le_right x y + localProd c e i inf_le_left inf_le_right x z
      unfold localProd
      rw [res_add,map_add,mul_add]
    map_smul' := by
      intro r y
      apply Subtype.ext
      funext i
      change localProd c e i inf_le_left inf_le_right x (r • y) =
        resR (inf_le_left : T ⊓ overlap c e i ≤ T) r * localProd c e i inf_le_left inf_le_right x y
      unfold localProd
      rw [res_smul,map_smul,smul_eq_mul,mul_left_comm] }
  map_add' := by
    intro x z
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    funext i
    change localProd c e i inf_le_left inf_le_right (x+z) y =
      localProd c e i inf_le_left inf_le_right x y + localProd c e i inf_le_left inf_le_right z y
    unfold localProd
    rw [res_add,map_add,add_mul]
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    funext i
    change localProd c e i inf_le_left inf_le_right (r • x) y =
      resR (inf_le_left : T ⊓ overlap c e i ≤ T) r * localProd c e i inf_le_left inf_le_right x y
    unfold localProd
    rw [res_smul,map_smul,smul_eq_mul,mul_assoc]

abbrev joint (T : Opens X) :
    sec M T ⊗[R X T] sec N T →ₗ[R X T] (prodAtlas c e).tuples T :=
  TensorProduct.lift (pairLin c e T)

local instance (A : Atlas X) (V : (Opens X)ᵒᵖ) :
    Module (X.presheaf.obj V) (A.groups.obj V) :=
  inferInstanceAs (Module (R X V.unop) (A.tuples V.unop))

def preTensor : ((underlying X).obj M ⊗ (underlying X).obj N) ⟶
    (underlying X).obj (prodAtlas c e).moduleSheaf where
  app V := ModuleCat.ofHom (joint c e V.unop)
  naturality := by
    intro V W f
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    exact (pair_res c e f.unop.le x y).symm

end Framing
end Descent
end ANNS.ChapterII.Ringed
