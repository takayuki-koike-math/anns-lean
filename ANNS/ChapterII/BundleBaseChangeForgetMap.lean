module

public import ANNS.ChapterII.BundleBaseChangeForget
public import ANNS.ChapterII.BundleBaseChangeTransport

/-! # ANNS II.3.99, II.3.103, II.3.108. Naturality and the pointwise formula when forgetting smoothness. -/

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
variable {T : TopCat.{0}} {U : Opens T} (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (V : T → Type) [∀ y, AddCommGroup (V y)] [∀ y, TopologicalSpace (V y)]
    [∀ y, Module ℂ (V y)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]
variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ y, Module ℝ (V y)] [VectorBundle ℝ F V]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E T]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,E)]
    (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G]
    (W : T → Type) [∀ y, AddCommGroup (W y)] [∀ y, TopologicalSpace (W y)]
    [∀ y, Module ℂ (W y)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ y, Module ℝ (W y)] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ,E)]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]

namespace Forget
variable (a : (smoothSections F V E).sheaf ⟶ (smoothSections G W E).sheaf)

def onMap : (continuousSections F V).sheaf ⟶ (continuousSections G W).sheaf :=
  transport (admissible F V E) (admissible G W E) a
    smooth_framed smooth_framed continuous_framed continuous_framed
    (fun _ ↦ Function.bijective_id) (fun _ ↦ Function.bijective_id)

theorem naturality :
    (inverse (GeometricPic.Smooth.inclusion E T)).map a ≫ (iso G W E).hom =
      (iso F V E).hom ≫ onMap F V E G W a :=
  transport_comm (admissible F V E) (admissible G W E) a
    smooth_framed smooth_framed continuous_framed continuous_framed
    (fun _ ↦ Function.bijective_id) (fun _ ↦ Function.bijective_id)

theorem onMap_apply (x : T) (v : V x) :
    Framed.family continuous_framed (onMap F V E G W a) x v =
      Framed.family smooth_framed a x v :=
  transport_apply (admissible F V E) (admissible G W E) a
    smooth_framed smooth_framed continuous_framed continuous_framed
    (fun _ ↦ Function.bijective_id) (fun _ ↦ Function.bijective_id) x v

end Forget

end ANNS.ChapterII.Ringed.BundleBaseChange
