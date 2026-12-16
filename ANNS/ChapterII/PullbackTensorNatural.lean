module

public import ANNS.ChapterII.PullbackTensorCompare

/-! # ANNS II.3.99, II.3.103–108. Bifunctoriality, with a sectionwise uniqueness principle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PullbackTensor

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk PullbackStalk
open TensorHom
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M N P Q : Modules.Mod Y} {U V W T : Opens Y} {x : X}


theorem pull_ext {A : Modules.Mod X} {u v : (inverse f).obj M ⟶ A}
    (h : ∀ (U : Opens Y) (a : sec M U), u.val.app (op (preimage f U)) (pullSection f M U a) =
      v.val.app (op (preimage f U)) (pullSection f M U a)) : u = v := by
  apply ((proposition_3_99_ii f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  ext1
  ext1 U
  apply ConcreteCategory.hom_ext
  exact h U.unop

theorem pull_tensor_ext {A : Modules.Mod X}
    {u v : (inverse f).obj ((Modules.tensor N).obj M) ⟶ A}
    (h : ∀ (U : Opens Y) (a : sec M U) (b : sec N U),
      u.val.app (op (preimage f U)) (pullSection f _ U (pureTensor a b)) =
        v.val.app (op (preimage f U)) (pullSection f _ U (pureTensor a b))) : u = v := by
  apply ((proposition_3_99_ii f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  exact pure_ext h

theorem natural_first (u : M ⟶ P) (N : Modules.Mod Y) :
    (inverse f).map ((Modules.tensor N).map u) ≫ map f P N =
      map f M N ≫ (Modules.tensor ((inverse f).obj N)).map ((inverse f).map u) := by
  apply pull_tensor_ext (M := M) (N := N) f
  intro U a b
  change (map f P N).val.app (op (preimage f U)) (((inverse f).map ((Modules.tensor N).map u)).val.app (op (preimage f U))
      (pullSection f _ U (pureTensor a b))) =
    ((Modules.tensor ((inverse f).obj N)).map ((inverse f).map u)).val.app (op (preimage f U)) ((map f M N).val.app (op (preimage f U)) (pullSection f _ U (pureTensor a b)))
  rw [← pullSection_natural,pureTensor_first,map_pure,map_pure,pureTensor_first,pullSection_natural]

theorem natural_second (M : Modules.Mod Y) (u : N ⟶ P) :
    (inverse f).map ((tensorSecond M).map u) ≫ map f M P =
      map f M N ≫ (tensorSecond ((inverse f).obj M)).map ((inverse f).map u) := by
  apply pull_tensor_ext (M := M) (N := N) f
  intro U a b
  change (map f M P).val.app (op (preimage f U)) (((inverse f).map ((tensorSecond M).map u)).val.app (op (preimage f U))
      (pullSection f _ U (pureTensor a b))) =
    ((tensorSecond ((inverse f).obj M)).map ((inverse f).map u)).val.app (op (preimage f U)) ((map f M N).val.app (op (preimage f U)) (pullSection f _ U (pureTensor a b)))
  rw [← pullSection_natural,pureTensor_second,map_pure,pureTensor_second,← pullSection_natural]
  exact map_pure f _ _

def firstIso (N : Modules.Mod Y) :
    Modules.tensor N ⋙ inverse f ≅ inverse f ⋙ Modules.tensor ((inverse f).obj N) :=
  NatIso.ofComponents (fun M ↦ iso f M N) (fun u ↦ natural_first f u N)

def secondIso (M : Modules.Mod Y) :
    tensorSecond M ⋙ inverse f ≅ inverse f ⋙ tensorSecond ((inverse f).obj M) :=
  NatIso.ofComponents (fun N ↦ iso f M N) (fun u ↦ natural_second f M u)

end ANNS.ChapterII.Ringed.PullbackTensor
