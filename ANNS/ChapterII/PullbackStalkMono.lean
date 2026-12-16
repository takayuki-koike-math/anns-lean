module

public import ANNS.ChapterII.PullbackStalkGerm

/-! # ANNS II.3.99 and II.3.107. Test injectivity after pullback by tensoring the maps on stalks. -/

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

variable {M N : Modules.Mod Y}

theorem naturality (g : M ⟶ N) :
    letI := algebra f x
    ∀ z : X.presheaf.stalk x ⊗[Y.presheaf.stalk (atBase f x)] stalk M (atBase f x),
      linearEquiv f x N ((pointMap (atBase f x) g).lTensor (X.presheaf.stalk x) z) =
        pointMap x ((inverse f).map g) (linearEquiv f x M z) := by
  let := algebra f x
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    rw [LinearMap.lTensor_tmul]
    exact pure_natural f x M g a v
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

theorem injective_iff (g : M ⟶ N) :
    letI := algebra f x
    Function.Injective (pointMap x ((inverse f).map g)) ↔
      Function.Injective ((pointMap (atBase f x) g).lTensor (X.presheaf.stalk x)) := by
  let := algebra f x
  have he := naturality f x g
  constructor
  · intro h a b e
    apply (linearEquiv f x M).injective
    apply h
    rw [← he,← he,e]
  · intro h a b e
    obtain ⟨v,rfl⟩ := (linearEquiv f x M).surjective a
    obtain ⟨w,rfl⟩ := (linearEquiv f x M).surjective b
    rw [← he,← he] at e
    exact congrArg (linearEquiv f x M) (h ((linearEquiv f x N).injective e))

def FlatAt : Prop :=
  letI := algebra f x
  Module.Flat (Y.presheaf.stalk (atBase f x)) (X.presheaf.stalk x)

theorem pullback_mono (h : ∀ x : X, FlatAt f x) (g : M ⟶ N) [Mono g] :
    Mono ((inverse f).map g) := by
  apply (TensorStalk.mono_iff _).mpr
  intro y
  let := algebra f y
  have : Module.Flat (Y.presheaf.stalk (atBase f y)) (X.presheaf.stalk y) := h y
  exact (injective_iff f y g).mpr (Module.Flat.lTensor_preserves_injective_linearMap
    (pointMap (atBase f y) g) ((TensorStalk.mono_iff _).mp inferInstance _))

theorem exact_of_stalk (h : ∀ x : X, FlatAt f x) : ExactFunctor (inverse f) := by
  have hr := (proposition_3_99_iii f).2
  refine ⟨(definition_3_38_left _).mpr ?_,hr⟩
  intro C hs
  have := hs.mono_f
  exact ⟨((definition_3_38_right _).mp hr C hs).1,pullback_mono f h C.f⟩

end ANNS.ChapterII.Ringed.PullbackStalk
