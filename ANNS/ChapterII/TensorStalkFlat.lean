module

public import ANNS.ChapterII.TensorStalkNaturality
public import ANNS.ChapterII.TensorStalkExact
public import ANNS.ChapterII.RingedFreeKernel

/-! # ANNS after II.3.104, Stacks 01CB. Every tensor functor is right exact. Stalkwise flat modules are flat. -/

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

variable (E : Modules.Mod X)

theorem tensor_zero : (Modules.tensor E).PreservesZeroMorphisms := by
  have := Twist.before_zero E
  exact inferInstanceAs ((Twist.before E ⋙ sheafify X).PreservesZeroMorphisms)

attribute [local instance] tensor_zero

theorem tensor_exact_iff (C : ShortComplex (Modules.Mod X)) :
    (C.map (Modules.tensor E)).Exact ↔ ∀ x : X,
      Function.Exact ((pointMap x C.f).rTensor (stalk E x)) ((pointMap x C.g).rTensor (stalk E x)) := by
  rw [exact_iff]
  apply forall_congr'
  intro x
  change Function.Exact (pointMap x ((Modules.tensor E).map C.f))
      (pointMap x ((Modules.tensor E).map C.g)) ↔ _
  constructor
  · intro h z
    obtain ⟨v,rfl⟩ := (tensorEquiv C.X₂ E x).surjective z
    rw [← tensorEquiv_first,← map_zero (tensorEquiv C.X₃ E x),
      (tensorEquiv C.X₃ E x).injective.eq_iff,h]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨tensorEquiv C.X₁ E x u,(tensorEquiv_first C.f u).symm⟩
    · rintro ⟨w,hw⟩
      obtain ⟨u,rfl⟩ := (tensorEquiv C.X₁ E x).surjective w
      exact ⟨u,(tensorEquiv C.X₂ E x).injective ((tensorEquiv_first C.f u).trans hw)⟩
  · intro h z
    rw [← (tensorEquiv C.X₃ E x).injective.eq_iff,tensorEquiv_first,map_zero,h]
    constructor
    · rintro ⟨w,hw⟩
      obtain ⟨u,rfl⟩ := (tensorEquiv C.X₁ E x).surjective w
      exact ⟨u,(tensorEquiv C.X₂ E x).injective ((tensorEquiv_first C.f u).trans hw)⟩
    · rintro ⟨u,rfl⟩
      exact ⟨tensorEquiv C.X₁ E x u,(tensorEquiv_first C.f u).symm⟩

theorem right_exact : RightExact (Modules.tensor E) := by
  apply (definition_3_38_right _).mpr
  intro C hs
  have := hs.epi_g
  refine ⟨⟨(C.map (Modules.tensor E)).zero,(tensor_exact_iff E C).mpr ?_⟩,Twist.tensor_epi E C.g⟩
  intro x
  obtain ⟨_,he,hg⟩ := (shortExact_iff C).mp hs x
  exact rTensor_exact (stalk E x) he hg

theorem tensor_mono_iff (f : M ⟶ N) :
    Mono ((Modules.tensor E).map f) ↔
      ∀ x : X, Function.Injective ((pointMap x f).rTensor (stalk E x)) := by
  rw [mono_iff]
  refine forall_congr' fun x ↦ ?_
  constructor
  · intro h a b he
    obtain ⟨a,rfl⟩ := (tensorEquiv M E x).surjective a
    obtain ⟨b,rfl⟩ := (tensorEquiv M E x).surjective b
    rw [← tensorEquiv_first,← tensorEquiv_first] at he
    exact congrArg (tensorEquiv M E x) (h ((tensorEquiv N E x).injective he))
  · intro h a b he
    apply (tensorEquiv M E x).injective
    apply h
    rw [← tensorEquiv_first,← tensorEquiv_first,he]

theorem flat_of_stalk (h : ∀ x : X, Module.Flat (X.presheaf.stalk x) (stalk E x)) :
    Modules.Flat E := by
  refine ⟨(definition_3_38_left _).mpr ?_,right_exact E⟩
  intro C hs
  refine ⟨((definition_3_38_right _).mp (right_exact E) C hs).1,(tensor_mono_iff E C.f).mpr ?_⟩
  intro x
  have := h x
  exact Module.Flat.rTensor_preserves_injective_linearMap (pointMap x C.f)
    ((mono_iff C.f).mp hs.mono_f x)

end ANNS.ChapterII.Ringed.TensorStalk
