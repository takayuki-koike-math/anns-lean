module

public import ANNS.ChapterII.BundleBaseChangeContinuous
public import ANNS.ChapterII.BundleSheafSmooth
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-! # ANNS II.3.99, II.3.103, II.3.108. Canonical comparison with the sheaf of smooth sections of the pullback bundle. -/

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

namespace Smooth
variable (f : ContMDiffMap 𝓘(ℝ,H) 𝓘(ℝ,E) S T ∞)

def morphism : (Functions.smooth 𝓘(ℝ,H) S).object ⟶ (Functions.smooth 𝓘(ℝ,E) T).object :=
  Functions.smoothMap f.contMDiff

abbrev family : FamilyOver (morphism f) V (f *ᵖ V) :=
  fun x ↦ (LinearMap.id : V (f x) →ₗ[ℂ] V (f x))

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,E)] in
theorem admissible :
    Admissible (morphism f) (smoothSections F V E) (smoothSections F (f *ᵖ V) H)
      (family V f) := by
  intro s D hs x hx
  have h := hs _ hx
  change ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,F)) ∞
    (fun y ↦ TotalSpace.mk' F y (s y)) (f x) at h
  change ContMDiffAt 𝓘(ℝ,H) (𝓘(ℝ,H).prod 𝓘(ℝ,F)) ∞
    (fun y : S ↦ TotalSpace.mk' F (E := f *ᵖ V) y (s (f y))) x
  rw [contMDiffAt_section_iff] at h ⊢
  exact h.comp x (f.contMDiff x)

variable [FiniteDimensional ℂ F]

def iso : (inverse (ringHom (morphism f))).obj (smoothSections F V E).sheaf ≅
    (smoothSections F (f *ᵖ V) H).sheaf :=
  (admissible F V f).iso smooth_framed smooth_framed (fun _ ↦ Function.bijective_id)

theorem iso_eval (s : sec (smoothSections F V E).sheaf U)
    (x : preimage (ringHom (morphism f)) U) :
    (smoothSections F (f *ᵖ V) H).ev
      ((iso F V f).hom.val.app (op (preimage (ringHom (morphism f)) U))
        (pullSection (ringHom (morphism f)) (smoothSections F V E).sheaf U s)) x =
      (smoothSections F V E).ev s ⟨f x.val,x.property⟩ :=
  (admissible F V f).hom_eval s x

end Smooth

end ANNS.ChapterII.Ringed.BundleBaseChange
