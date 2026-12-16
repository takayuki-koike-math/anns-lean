module

public import ANNS.ChapterII.PullbackStalkFlat
public import Mathlib.RingTheory.Flat.Equalizer

/-! # ANNS II.3.99 and II.3.107. Short exact sequences with flat quotient are preserved without any flatness hypothesis on the morphism. -/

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


variable {C : ShortComplex (Modules.Mod Y)}

theorem pure_left (h : C.ShortExact) (h₃ : Modules.Flat C.X₃) (y : Y)
    (A : Type u) [AddCommGroup A] [Module (Y.presheaf.stalk y) A] :
    Function.Injective ((pointMap y C.f).lTensor A) := by
  have := (TensorStalk.flat_iff C.X₃).mp h₃ y
  obtain ⟨hi,he,hs⟩ := (TensorStalk.shortExact_iff C).mp h y
  exact LinearMap.lTensor_injective_of_exact_of_flat _ hs _ hi he A

theorem inverse_zero : (inverse f).PreservesZeroMorphisms := by
  have : (inverse f).IsLeftAdjoint := (proposition_3_99_ii f).isLeftAdjoint
  infer_instance

attribute [local instance] inverse_zero

theorem short_pullback (h : C.ShortExact) (h₃ : Modules.Flat C.X₃) :
    (C.map (inverse f)).ShortExact := by
  obtain ⟨he,hs⟩ := (definition_3_38_right _).mp (proposition_3_99_iii f).2 C h
  refine ShortComplex.ShortExact.mk' he.2 ((TensorStalk.mono_iff _).mpr ?_) hs
  intro y
  let := algebra f y
  exact (injective_iff f y C.f).mpr (pure_left h h₃ (atBase f y) (X.presheaf.stalk y))

theorem pure_right (h : C.ShortExact) (h₃ : Modules.Flat C.X₃) (y : Y)
    (A : Type u) [AddCommGroup A] [Module (Y.presheaf.stalk y) A] :
    Function.Injective ((pointMap y C.f).rTensor A) := by
  have eq (z : stalk C.X₁ y ⊗[Y.presheaf.stalk y] A) :
      (pointMap y C.f).lTensor A ((TensorProduct.comm _ _ _) z) =
        (TensorProduct.comm _ _ _) ((pointMap y C.f).rTensor A z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  intro a b e
  apply (TensorProduct.comm _ _ _).injective
  apply pure_left h h₃ y A
  rw [eq,eq,e]

attribute [local instance] TensorStalk.tensor_zero

theorem short_tensor (h : C.ShortExact) (h₃ : Modules.Flat C.X₃) (M : Modules.Mod Y) :
    (C.map (Modules.tensor M)).ShortExact := by
  obtain ⟨he,hs⟩ := (definition_3_38_right _).mp (TensorStalk.right_exact M) C h
  exact ShortComplex.ShortExact.mk' he.2 ((tensor_mono_iff M C.f).mpr
    fun y ↦ pure_right h h₃ y (stalk M y)) hs

end ANNS.ChapterII.Ringed.PullbackStalk
