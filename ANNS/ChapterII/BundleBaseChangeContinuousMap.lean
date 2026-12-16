module

public import ANNS.ChapterII.BundleBaseChangeContinuous
public import ANNS.ChapterII.BundleBaseChangeTransport

/-! # ANNS II.3.99, II.3.103, II.3.108. Naturality and the pointwise formula for continuous pullback. -/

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
    (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G]
    (W : T → Type) [∀ y, AddCommGroup (W y)] [∀ y, TopologicalSpace (W y)]
    [∀ y, Module ℂ (W y)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]

namespace Continuous
variable (f : C(S,T))
variable (a : (continuousSections F V).sheaf ⟶ (continuousSections G W).sheaf)

def onMap : (continuousSections F (f *ᵖ V)).sheaf ⟶ (continuousSections G (f *ᵖ W)).sheaf :=
  transport (admissible F V f) (admissible G W f) a
    continuous_framed continuous_framed continuous_framed continuous_framed
    (fun _ ↦ Function.bijective_id) (fun _ ↦ Function.bijective_id)

theorem naturality :
    (inverse (ringHom (morphism f))).map a ≫ (iso G W f).hom =
      (iso F V f).hom ≫ onMap F V G W f a :=
  transport_comm (admissible F V f) (admissible G W f) a
    continuous_framed continuous_framed continuous_framed continuous_framed
    (fun _ ↦ Function.bijective_id) (fun _ ↦ Function.bijective_id)

theorem onMap_apply (x : S) (v : V (f x)) :
    Framed.family continuous_framed (onMap F V G W f a) x v =
      Framed.family continuous_framed a (f x) v :=
  transport_apply (admissible F V f) (admissible G W f) a
    continuous_framed continuous_framed continuous_framed continuous_framed
    (fun _ ↦ Function.bijective_id) (fun _ ↦ Function.bijective_id) x v

end Continuous

end ANNS.ChapterII.Ringed.BundleBaseChange
