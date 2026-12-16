module

public import ANNS.ChapterII.PullbackStalkCriterion
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # ANNS II.3.98, II.3.107, II.3.110. Exact pullback along a morphism of locally ringed spaces detects injectivity on every stalk. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PointFiber

open Modules PullbackStalk
universe u

theorem injective_of_local_flat {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (g : A →+* B) [IsLocalHom g] (h : g.Flat) :
    Function.Injective g := by
  let := g.toAlgebra
  have : Module.Flat A B := h
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom g)
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective A B

variable {S T : LocallyRingedSpace.{u}} (g : S ⟶ T)

theorem injective_of_exact (h : ExactFunctor (inverse g.toShHom)) (s : S) :
    Function.Injective (g.stalkMap s).hom :=
  injective_of_local_flat (g.stalkMap s).hom ((exact_iff g.toShHom).mp h s)

theorem exact_iff_injective (hs : ∀ s : S, Function.Surjective (g.stalkMap s).hom) :
    ExactFunctor (inverse g.toShHom) ↔ ∀ s : S, Function.Injective (g.stalkMap s).hom := by
  refine ⟨injective_of_exact g,fun h ↦ (exact_iff g.toShHom).mpr fun s ↦ ?_⟩
  exact RingHom.Flat.of_bijective (f := (g.stalkMap s).hom) ⟨h s,hs s⟩

end ANNS.ChapterII.Ringed.PointFiber
