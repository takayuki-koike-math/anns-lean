module

public import ANNS.ChapterII.TensorStalkSkyMap
public import ANNS.ChapterII.TensorStalkFlat

/-! # ANNS after II.3.104, Stacks 01CB. Flatness is equivalent to flatness at every stalk. -/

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

namespace Sky
variable {A C : Type u} [AddCommGroup A] [Module (X.presheaf.stalk x) A]
    [AddCommGroup C] [Module (X.presheaf.stalk x) C]
    (f : A →ₗ[X.presheaf.stalk x] C)

theorem tensor_map (G : Type u) [AddCommGroup G] [Module (X.presheaf.stalk x) G]
    (z : A ⊗[X.presheaf.stalk x] G) :
    (pointMap x (map f)).rTensor G ((equiv x A).rTensor G z) =
      (equiv x C).rTensor G (f.rTensor G z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    change (pointMap x (map f) (equiv x A a)) ⊗ₜ[X.presheaf.stalk x] b = _
    rw [equiv_map]
    rfl
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

end Sky

variable (E : Modules.Mod X)

theorem flat_stalk (h : Modules.Flat E) (x : X) :
    Module.Flat (X.presheaf.stalk x) (stalk E x) := by
  apply Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr
  intro A C _ _ _ _ f hf
  have : Mono (Sky.map f) := Sky.mono f hf
  have : PreservesFiniteLimits (Modules.tensor E) := h.1
  have hm := (tensor_mono_iff E (Sky.map f)).mp (Functor.map_mono _ _) x
  intro a b he
  apply ((Sky.equiv x A).rTensor (stalk E x)).injective
  apply hm
  rw [Sky.tensor_map,Sky.tensor_map,he]

theorem flat_iff : Modules.Flat E ↔
    ∀ x : X, Module.Flat (X.presheaf.stalk x) (stalk E x) :=
  ⟨flat_stalk E,flat_of_stalk E⟩

end ANNS.ChapterII.Ringed.TensorStalk
