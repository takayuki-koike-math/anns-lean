module

public import ANNS.ChapterII.BundleBaseChangeSmooth
public import ANNS.ChapterII.BundleSheafSmoothMap

/-! # ANNS II.3.99, II.3.103, II.3.108. Maps from the pullback sheaf are smooth bundle maps on the pullback total space. -/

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
    (W : S → Type) [∀ y, AddCommGroup (W y)] [∀ y, TopologicalSpace (W y)]
    [∀ y, Module ℂ (W y)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ y, Module ℝ (W y)] [VectorBundle ℝ G W]
    [FiniteDimensional ℂ F]

namespace Smooth
variable (f : ContMDiffMap 𝓘(ℝ,H) 𝓘(ℝ,E) S T ∞)

open Splitting

abbrev Arrows := {q : ∀ x : S, (f *ᵖ V) x →L[ℂ] W x //
  ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,F)) (𝓘(ℝ,H).prod 𝓘(ℝ,G)) ∞ (bundleMap F G q)}

def maps :
    ((inverse (ringHom (morphism f))).obj (smoothSections F V E).sheaf ⟶
      (smoothSections G W H).sheaf) ≃ Arrows F V G W f :=
  (Iso.homCongr (iso F V f) (Iso.refl _)).trans <|
    (Framed.homEquiv smooth_framed (smoothSections G W H)).trans
      { toFun := fun b ↦ ⟨onFibers F G b.val,b.property.smooth⟩
        invFun := fun q ↦ ⟨fun x ↦ (q.val x).toLinearMap,compatible_smooth q.property⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }

theorem maps_eval (a : (inverse (ringHom (morphism f))).obj (smoothSections F V E).sheaf ⟶
    (smoothSections G W H).sheaf) (s : sec (smoothSections F V E).sheaf U)
    (x : preimage (ringHom (morphism f)) U) :
    (maps F V G W f a).val x.val ((smoothSections F V E).ev s ⟨f x.val,x.property⟩) =
      (smoothSections G W H).ev (a.val.app (op (preimage (ringHom (morphism f)) U))
        (pullSection (ringHom (morphism f)) (smoothSections F V E).sheaf U s)) x := by
  let e := iso F V f
  let c := e.inv ≫ a
  have he : e.hom ≫ c = a := by simp [c]
  let t := pullSection (ringHom (morphism f)) (smoothSections F V E).sheaf U s
  let D := preimage (ringHom (morphism f)) U
  rw [← iso_eval F V f s x]
  change Framed.family smooth_framed c x.val ((smoothSections F (f *ᵖ V) H).ev
    (e.hom.val.app (op D) t) x) = _
  rw [← Framed.family_apply]
  exact congrArg (fun a ↦ (smoothSections G W H).ev (SheafOfModules.Hom.val a |>.app (op D) <| t) x) he

end Smooth

end ANNS.ChapterII.Ringed.BundleBaseChange
