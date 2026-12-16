module

public import ANNS.ChapterII.TensorHomAdjunction

/-! # ANNS II.3.103–108. Naturality of general evaluation in its two variables. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.TensorHom

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T : Opens X} {M N P Q : Modules.Mod X}


open InternalHom

theorem evaluate_post (M : Modules.Mod X) (u : N ⟶ P) :
    (Modules.tensor M).map (post M u) ≫ evaluate M P = evaluate M N ≫ u := by
  rw [evaluate,evaluate,← uncurry_left,← uncurry_right,Category.comp_id,Category.id_comp]

theorem evaluate_pre (u : M ⟶ N) (P : Modules.Mod X) :
    (Modules.tensor M).map (pre u P) ≫ evaluate M P =
      (tensorSecond (homSheaf N P)).map u ≫ evaluate N P := by
  rw [evaluate,evaluate,← uncurry_left,← uncurry_pre,Category.comp_id,Category.id_comp]

theorem evaluate_curry (g : M ⟶ homSheaf N P) :
    (Modules.tensor N).map g ≫ evaluate N P = uncurry g := by
  rw [evaluate,← uncurry_left,Category.comp_id]

theorem uncurry_injective :
    Function.Injective (uncurry (M := M) (N := N) (P := P)) :=
  (equiv M N P).symm.injective

theorem curry_injective :
    Function.Injective (TensorHom.curry (M := M) (N := N) (P := P)) :=
  (equiv M N P).injective

end ANNS.ChapterII.Ringed.TensorHom
