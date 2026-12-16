module

public import ANNS.ChapterII.FreeExactExtension
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Algebra.Exact.Basic

/-! # ANNS II.3.103, II.3.108. A finite projective kernel on each stalk and freeness for local rings (Stacks 00NZ). -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms.Sequence

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}

variable {C : ShortComplex (Modules.Mod X)} (h : C.ShortExact)
    (h₂ : FiniteLocallyFree C.X₂) (h₃ : FiniteLocallyFree C.X₃)

include h h₃ in
theorem split_at (x : X) :
    ∃ l, l ∘ₗ (pointMap x C.f) = LinearMap.id := by
  have := StalkBasis.locally_free h₃.locallyFree x
  obtain ⟨hi,he,hs⟩ := (TensorStalk.shortExact_iff _).mp h x
  exact ((he.split_tfae hi hs).out 1 2).mp
    (Module.projective_lifting_property (pointMap x C.g) LinearMap.id hs)

include h h₂ h₃ in
theorem kernel_at (x : X) :
    Module.Projective (X.presheaf.stalk x) (stalk C.X₁ x) ∧
    Module.Finite (X.presheaf.stalk x) (stalk C.X₁ x) := by
  obtain ⟨l,hl⟩ := split_at h h₃ x
  have := StalkBasis.locally_free h₂.locallyFree x
  have := Family.finite_stalk h₂.finiteType x
  have hs : Function.Surjective l :=
    fun v ↦ ⟨pointMap x C.f v,LinearMap.congr_fun hl v⟩
  exact ⟨Module.Projective.of_split _ _ hl,Module.Finite.of_surjective l hs⟩

include h h₂ h₃ in
theorem kernel_free (x : X) [IsLocalRing (X.presheaf.stalk x)] :
    Module.Free (X.presheaf.stalk x) (stalk C.X₁ x) := by
  obtain ⟨hp,hf⟩ := kernel_at h h₂ h₃ x
  exact Module.free_of_flat_of_isLocalRing

end ANNS.ChapterII.Ringed.FreeGerms.Sequence
