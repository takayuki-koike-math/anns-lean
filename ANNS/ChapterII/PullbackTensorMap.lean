module

public import ANNS.ChapterII.TensorHomCurry
public import ANNS.ChapterII.FramePullbackCoefficients

/-! # ANNS II.3.99, II.3.103–108. The canonical map on sections, using the units of both adjunctions. -/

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


open FramePullback

abbrev both (M N : Modules.Mod Y) :=
  (Modules.tensor ((inverse f).obj N)).obj ((inverse f).obj M)

theorem pullSection_add (a b : sec M U) :
    pullSection f M U (a + b) = pullSection f M U a + pullSection f M U b :=
  map_add (((proposition_3_99_ii f).unit.app M).val.app (op U)).hom a b

def pairing (M N : Modules.Mod Y) : Bilinear M N ((direct f).obj (both f M N)) where
  component U := {
    toFun a := {
      toFun b := pureTensor (pullSection f M U a) (pullSection f N U b)
      map_add' b c := by rw [pullSection_add,pure_add₂]
      map_smul' r b := by
        rw [pullSection_smul,pure_smul₂]
        rfl }
    map_add' a c := by
      apply LinearMap.ext
      intro b
      exact (congrArg (pureTensor · (pullSection f N U b)) (pullSection_add f a c)).trans
        (pure_add₁ _ _ _)
    map_smul' r a := by
      apply LinearMap.ext
      intro b
      exact (congrArg (pureTensor · (pullSection f N U b)) (pullSection_smul f r a)).trans
        (pure_smul₁ _ _ _) }
  restrict := by
    intro U V i a b
    exact (pureTensor_res (le f i) (pullSection f M U a) (pullSection f N U b)).trans
      (congrArg₂ pureTensor (pullSection_res f M i a).symm (pullSection_res f N i b).symm)

def map (M N : Modules.Mod Y) :
    (inverse f).obj ((Modules.tensor N).obj M) ⟶ both f M N :=
  ((proposition_3_99_ii f).homEquiv _ _).symm (pairing f M N).lift

theorem map_pure (a : sec M U) (b : sec N U) :
    (map f M N).val.app (op (preimage f U)) (pullSection f _ U (pureTensor a b)) =
      pureTensor (pullSection f M U a) (pullSection f N U b) := by
  have he := ((proposition_3_99_ii f).homEquiv _ _).apply_symm_apply (pairing f M N).lift
  rw [Adjunction.homEquiv_unit] at he
  exact (congrArg (fun g ↦ g.val.app (op U) (pureTensor a b)) he).trans
    ((pairing f M N).lift_pure a b)

end ANNS.ChapterII.Ringed.PullbackTensor
