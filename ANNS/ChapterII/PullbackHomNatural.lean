module

public import ANNS.ChapterII.PullbackHomIso
public import ANNS.ChapterII.PullbackTensorNatural
public import ANNS.ChapterII.TensorHomNaturality

/-! # ANNS II.3.99, II.3.103–108. Naturality of pullback comparison in both arguments, even when it is not an isomorphism. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PullbackHom

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk PullbackStalk
open TensorHom InternalHom PullbackTensor
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M N P Q : Modules.Mod Y} {U V W T : Opens Y} {x : X}


theorem inv_first (u : M ⟶ P) (N : Modules.Mod Y) :
    (Modules.tensor ((inverse f).obj N)).map ((inverse f).map u) ≫
        (PullbackTensor.iso f P N).inv =
      (PullbackTensor.iso f M N).inv ≫ (inverse f).map ((Modules.tensor N).map u) :=
  (PullbackTensor.firstIso f N).inv.naturality u

theorem inv_second (M : Modules.Mod Y) (u : N ⟶ P) :
    (tensorSecond ((inverse f).obj M)).map ((inverse f).map u) ≫
        (PullbackTensor.iso f M P).inv =
      (PullbackTensor.iso f M N).inv ≫ (inverse f).map ((tensorSecond M).map u) :=
  (PullbackTensor.secondIso f M).inv.naturality u

theorem natural_post (M : Modules.Mod Y) (u : N ⟶ P) :
    (inverse f).map (post M u) ≫ comparison f M P =
      comparison f M N ≫ post ((inverse f).obj M) ((inverse f).map u) := by
  apply TensorHom.uncurry_injective
  rw [uncurry_left,uncurry_right,comparison,comparison,uncurry_curry,uncurry_curry,
    ← Category.assoc,inv_first,Category.assoc,← Functor.map_comp,evaluate_post,
    Functor.map_comp,Category.assoc]

theorem natural_pre (u : M ⟶ N) (P : Modules.Mod Y) :
    (inverse f).map (pre u P) ≫ comparison f M P =
      comparison f N P ≫ pre ((inverse f).map u) ((inverse f).obj P) := by
  apply TensorHom.uncurry_injective
  rw [uncurry_left,uncurry_pre,comparison,comparison,uncurry_curry,uncurry_curry,
    ← Category.assoc,inv_first,← Category.assoc _ _ ((inverse f).map (evaluate N P)),
    inv_second,Category.assoc,← Functor.map_comp,evaluate_pre,
    Functor.map_comp,Category.assoc]

def functorIso (h : FiniteLocallyFree M) :
    InternalHom.functor M ⋙ inverse f ≅ inverse f ⋙ InternalHom.functor ((inverse f).obj M) :=
  NatIso.ofComponents (fun N ↦ iso f h N) (fun u ↦ natural_post f M u)

end ANNS.ChapterII.Ringed.PullbackHom
