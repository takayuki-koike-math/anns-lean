module

public import ANNS.ChapterII.PullbackStalkMono
public import ANNS.ChapterII.TensorStalkCriterion

/-! # ANNS II.3.99 and II.3.107. The stalk criterion for exact pullback, including necessity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PullbackStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) (x : X) {U : Opens Y} {V : Opens X}

namespace Test
open TensorStalk.Sky
variable (y : Y)
variable {A C : Type u} [AddCommGroup A] [Module (Y.presheaf.stalk y) A]
    [AddCommGroup C] [Module (Y.presheaf.stalk y) C]
    (f : A →ₗ[Y.presheaf.stalk y] C)

theorem tensor_map_left (G : Type u) [AddCommGroup G] [Module (Y.presheaf.stalk y) G]
    (z : G ⊗[Y.presheaf.stalk y] A) :
    (pointMap y (Sky.map f)).lTensor G ((equiv y A).lTensor G z) =
      (equiv y C).lTensor G (f.lTensor G z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    change a ⊗ₜ[Y.presheaf.stalk y] (pointMap y (Sky.map f) (equiv y A b)) = _
    rw [equiv_map]
    rfl
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

end Test

theorem flatAt_of_exact (h : ExactFunctor (inverse f)) : FlatAt f x := by
  let := algebra f x
  apply Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr
  intro A C _ _ _ _ g hg
  have : Mono (Sky.map g) := Sky.mono g hg
  have : PreservesFiniteLimits (inverse f) := h.1
  have hm := (injective_iff f x (Sky.map g)).mp ((TensorStalk.mono_iff _).mp
    (Functor.map_mono (inverse f) (Sky.map g)) x)
  intro a b e
  apply ((Sky.equiv (atBase f x) A).lTensor (X.presheaf.stalk x)).injective
  apply hm
  rw [Test.tensor_map_left,Test.tensor_map_left,e]

theorem exact_iff : ExactFunctor (inverse f) ↔ ∀ x : X, FlatAt f x :=
  ⟨fun h x ↦ flatAt_of_exact f x h,exact_of_stalk f⟩

theorem flatAt_of_asModule (h : Modules.Flat (asModule f)) : FlatAt f x :=
  flatAt_of_exact f x (proposition_3_107_flat f h)

end ANNS.ChapterII.Ringed.PullbackStalk
