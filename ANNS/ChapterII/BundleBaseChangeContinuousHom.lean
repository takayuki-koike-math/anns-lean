module

public import ANNS.ChapterII.BundleBaseChangeContinuous
public import ANNS.ChapterII.BundleSheafContinuousMap

/-! # ANNS II.3.99, II.3.103, II.3.108. Maps from the pullback sheaf are continuous bundle maps on the pullback total space. -/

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
    (W : S → Type) [∀ y, AddCommGroup (W y)] [∀ y, TopologicalSpace (W y)]
    [∀ y, Module ℂ (W y)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W]
    [FiniteDimensional ℂ F]

namespace Continuous
variable (f : C(S,T))

open Splitting

abbrev Arrows := {q : ∀ x : S, (f *ᵖ V) x →L[ℂ] W x //
  _root_.Continuous (bundleMap F G q)}

def maps :
    ((inverse (ringHom (morphism f))).obj (continuousSections F V).sheaf ⟶
      (continuousSections G W).sheaf) ≃ Arrows F V G W f :=
  (Iso.homCongr (iso F V f) (Iso.refl _)).trans <|
    (Framed.homEquiv continuous_framed (continuousSections G W)).trans
      { toFun := fun b ↦ ⟨onFibers F G b.val,b.property.continuous⟩
        invFun := fun q ↦ ⟨fun x ↦ (q.val x).toLinearMap,compatible_continuous q.property⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }

theorem maps_eval (a : (inverse (ringHom (morphism f))).obj (continuousSections F V).sheaf ⟶
    (continuousSections G W).sheaf) (s : sec (continuousSections F V).sheaf U)
    (x : preimage (ringHom (morphism f)) U) :
    (maps F V G W f a).val x.val ((continuousSections F V).ev s ⟨f x.val,x.property⟩) =
      (continuousSections G W).ev (a.val.app (op (preimage (ringHom (morphism f)) U))
        (pullSection (ringHom (morphism f)) (continuousSections F V).sheaf U s)) x := by
  let e := iso F V f
  let c := e.inv ≫ a
  have he : e.hom ≫ c = a := by simp [c]
  let t := pullSection (ringHom (morphism f)) (continuousSections F V).sheaf U s
  let D := preimage (ringHom (morphism f)) U
  rw [← iso_eval F V f s x]
  change Framed.family continuous_framed c x.val ((continuousSections F (f *ᵖ V)).ev
    (e.hom.val.app (op D) t) x) = _
  rw [← Framed.family_apply]
  exact congrArg (fun a ↦ (continuousSections G W).ev (SheafOfModules.Hom.val a |>.app (op D) <| t) x) he

end Continuous

end ANNS.ChapterII.Ringed.BundleBaseChange
