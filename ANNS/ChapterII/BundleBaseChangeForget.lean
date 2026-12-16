module

public import ANNS.ChapterII.BundleBaseChangeSmooth
public import ANNS.ChapterII.GeometricPicCoefficients

/-! # ANNS II.3.99, II.3.103, II.3.108. Extension of scalars from smooth to continuous functions for every finite-rank smooth bundle. -/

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

namespace Forget

variable (T) in
def morphism : (Functions.continuous T).object ⟶ (Functions.smooth 𝓘(ℝ,E) T).object :=
  Functions.morphism _ _ (𝟙 T) (fun _ _ h ↦ (Functions.smooth 𝓘(ℝ,E) T).cont h)

theorem eq_inclusion :
    ringHom (morphism T E) = GeometricPic.Smooth.inclusion E T := rfl

abbrev family : FamilyOver (morphism T E) V V :=
  fun x ↦ (LinearMap.id : V x →ₗ[ℂ] V x)

theorem admissible :
    Admissible (morphism T E) (smoothSections F V E) (continuousSections F V) (family V E) := by
  intro s D hs x hx
  have h := hs x hx
  change ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,F)) ∞
    (fun y ↦ TotalSpace.mk' F y (s y)) x at h
  exact h.continuousAt

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,E)] [FiniteDimensional ℂ F]

def iso : (inverse (GeometricPic.Smooth.inclusion E T)).obj (smoothSections F V E).sheaf ≅
    (continuousSections F V).sheaf :=
  (admissible F V E).iso smooth_framed continuous_framed (fun _ ↦ Function.bijective_id)

theorem iso_eval (s : sec (smoothSections F V E).sheaf U) (x : U) :
    (continuousSections F V).ev ((iso F V E).hom.val.app (op U)
      (pullSection (GeometricPic.Smooth.inclusion E T) (smoothSections F V E).sheaf U s)) x =
      (smoothSections F V E).ev s x :=
  (admissible F V E).hom_eval s x

end Forget

end ANNS.ChapterII.Ringed.BundleBaseChange
