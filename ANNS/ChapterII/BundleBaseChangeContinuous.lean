module

public import ANNS.ChapterII.BundleBaseChangeIso
public import ANNS.ChapterII.BundleSheafContinuous
public import Mathlib.Topology.VectorBundle.Constructions

/-! # ANNS II.3.99, II.3.103, II.3.108. The sheaf of sections of the usual pullback bundle for any continuous map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleBaseChange

open Bundle Topology Filter
open Modules Descent.Frame BundleSections
open PullbackStalk (pullSection preimage)
open scoped Manifold ContDiff
variable {S T : TopCat.{0}} {U : Opens T} (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (V : T → Type) [∀ y, AddCommGroup (V y)] [∀ y, TopologicalSpace (V y)]
    [∀ y, Module ℂ (V y)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]

/-- mathlib supplies the monoid and module instances on a pullback. The group
instance is definitionally the one on the original fiber. -/
scoped instance pullbackGroup {Y X : Type} (D : Y → Type) [∀ y, AddCommGroup (D y)]
    (g : X → Y) (x : X) : AddCommGroup ((g *ᵖ D) x) :=
  inferInstanceAs (AddCommGroup (D (g x)))

namespace Continuous
variable (f : C(S,T))

def morphism : (Functions.continuous S).object ⟶ (Functions.continuous T).object :=
  Functions.morphism _ _ (TopCat.ofHom f)
    (fun _ _ h ↦ ContinuousAt.comp h f.continuous.continuousAt)

abbrev family : FamilyOver (morphism f) V (f *ᵖ V) := fun x ↦ (LinearMap.id : V (f x) →ₗ[ℂ] V (f x))

theorem admissible :
    Admissible (morphism f) (continuousSections F V) (continuousSections F (f *ᵖ V))
      (family V f) := by
  intro s D hs x hx
  have h := hs _ hx
  change ContinuousAt (fun y ↦ TotalSpace.mk' F y (s y)) (f x) at h
  change ContinuousAt (fun y : S ↦ TotalSpace.mk' F (E := f *ᵖ V) y (s (f y))) x
  rw [FiberBundle.continuousAt_section] at h ⊢
  exact h.comp f.continuous.continuousAt

variable [FiniteDimensional ℂ F]

def iso : (inverse (ringHom (morphism f))).obj (continuousSections F V).sheaf ≅
    (continuousSections F (f *ᵖ V)).sheaf :=
  (admissible F V f).iso continuous_framed continuous_framed (fun _ ↦ Function.bijective_id)

theorem iso_eval (s : sec (continuousSections F V).sheaf U)
    (x : preimage (ringHom (morphism f)) U) :
    (continuousSections F (f *ᵖ V)).ev
      ((iso F V f).hom.val.app (op (preimage (ringHom (morphism f)) U))
        (pullSection (ringHom (morphism f)) (continuousSections F V).sheaf U s)) x =
      (continuousSections F V).ev s ⟨f x.val,x.property⟩ :=
  (admissible F V f).hom_eval s x

end Continuous

end ANNS.ChapterII.Ringed.BundleBaseChange
