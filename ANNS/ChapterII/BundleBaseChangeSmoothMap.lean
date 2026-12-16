module

public import ANNS.ChapterII.BundleBaseChangeSmooth
public import ANNS.ChapterII.BundleBaseChangeTransport

/-! # ANNS II.3.99, II.3.103, II.3.108. Naturality and the pointwise formula for smooth pullback. -/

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
variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ y, Module ℝ (V y)] [VectorBundle ℝ F V]
    {H E : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E T]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,E)]
    (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G]
    (W : T → Type) [∀ y, AddCommGroup (W y)] [∀ y, TopologicalSpace (W y)]
    [∀ y, Module ℂ (W y)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ y, Module ℝ (W y)] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ,E)]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]

namespace Smooth
variable (f : ContMDiffMap 𝓘(ℝ,H) 𝓘(ℝ,E) S T ∞)
variable (a : (smoothSections F V E).sheaf ⟶ (smoothSections G W E).sheaf)

def onMap : (smoothSections F (f *ᵖ V) H).sheaf ⟶ (smoothSections G (f *ᵖ W) H).sheaf :=
  transport (admissible F V f) (admissible G W f) a
    smooth_framed smooth_framed smooth_framed smooth_framed
    (fun _ ↦ Function.bijective_id) (fun _ ↦ Function.bijective_id)

theorem naturality :
    (inverse (ringHom (morphism f))).map a ≫ (iso G W f).hom =
      (iso F V f).hom ≫ onMap F V G W f a :=
  transport_comm (admissible F V f) (admissible G W f) a
    smooth_framed smooth_framed smooth_framed smooth_framed
    (fun _ ↦ Function.bijective_id) (fun _ ↦ Function.bijective_id)

theorem onMap_apply (x : S) (v : V (f x)) :
    Framed.family smooth_framed (onMap F V G W f a) x v =
      Framed.family smooth_framed a (f x) v :=
  transport_apply (admissible F V f) (admissible G W f) a
    smooth_framed smooth_framed smooth_framed smooth_framed
    (fun _ ↦ Function.bijective_id) (fun _ ↦ Function.bijective_id) x v

end Smooth

end ANNS.ChapterII.Ringed.BundleBaseChange
