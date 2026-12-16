module

public import ANNS.ChapterII.TensorStalkPoint

/-! # ANNS after II.3.104, Stacks 01CB. Naturality of the comparison in both variables. -/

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

theorem fromTensor_first (f : M ⟶ P) (v : target M N x) :
    pointMap x ((Modules.tensor N).map f) (fromTensor M N x v) =
      fromTensor P N x ((pointMap x f).rTensor (stalk N x) v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨U,hu,s,t,rfl,rfl⟩ := two a b
    rw [fromTensor_pure,pointMap_germ,pureTensor_first,LinearMap.rTensor_tmul,
      pointMap_germ,fromTensor_pure]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

theorem fromTensor_second (f : N ⟶ P) (v : target M N x) :
    pointMap x ((tensorSecond M).map f) (fromTensor M N x v) =
      fromTensor M P x ((pointMap x f).lTensor (stalk M x) v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨U,hu,s,t,rfl,rfl⟩ := two a b
    rw [fromTensor_pure,LinearMap.lTensor_tmul,pointMap_germ f,fromTensor_pure]
    exact (pointMap_germ ((tensorSecond M).map f) hu (pureTensor s t)).trans
      (congrArg (germ ((Modules.tensor P).obj M) hu) (pureTensor_second f s t))
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

theorem tensorEquiv_first (f : M ⟶ P) (z : stalk ((Modules.tensor N).obj M) x) :
    tensorEquiv P N x (pointMap x ((Modules.tensor N).map f) z) =
      (pointMap x f).rTensor (stalk N x) (tensorEquiv M N x z) := by
  obtain ⟨v,rfl⟩ := (Function.RightInverse.surjective
    (show Function.RightInverse (compare M N x) (fromTensor M N x) from right)) z
  change compare P N x _ = (pointMap x f).rTensor (stalk N x) (compare M N x _)
  rw [fromTensor_first,left,left]

theorem tensorEquiv_second (f : N ⟶ P) (z : stalk ((Modules.tensor N).obj M) x) :
    tensorEquiv M P x (pointMap x ((tensorSecond M).map f) z) =
      (pointMap x f).lTensor (stalk M x) (tensorEquiv M N x z) := by
  obtain ⟨v,rfl⟩ := (Function.RightInverse.surjective
    (show Function.RightInverse (compare M N x) (fromTensor M N x) from right)) z
  change compare M P x _ = (pointMap x f).lTensor (stalk M x) (compare M N x _)
  rw [fromTensor_second,left,left]

def firstIso (N : Modules.Mod X) (x : X) :
    Modules.tensor N ⋙ point x ≅ point x ⋙ tensorRight ((point x).obj N) :=
  NatIso.ofComponents (fun M ↦ (tensorEquiv M N x).toModuleIso) (fun f ↦
    ConcreteCategory.hom_ext _ _ (tensorEquiv_first (N := N) (x := x) f))

def secondIso (M : Modules.Mod X) (x : X) :
    tensorSecond M ⋙ point x ≅ point x ⋙ tensorLeft ((point x).obj M) :=
  NatIso.ofComponents (fun N ↦ (tensorEquiv M N x).toModuleIso) (fun f ↦
    ConcreteCategory.hom_ext _ _ (tensorEquiv_second (M := M) (x := x) f))

end ANNS.ChapterII.Ringed.TensorStalk
