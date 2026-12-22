module

public import ANNSUedaBridge.LayerModule
public import ANNSUedaBridge.CenterGlobalFinite
public import ANNSUedaBridge.GermModuleAction

/-! # ANNS IV.6.13. Sheaf of modules on the reduced center with underlying group sheaf Iᵐ/Iᵐ⁺¹. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer
namespace Center.Layer
set_option maxHeartbeats 240000
set_option Elab.async false
variable {J : Type} {Ω : Set X} {U V W : Opens C} {n : ℕ} {p : C}


open Opposite Oka.Grauert
attribute [local instance] module

def action (C : Set X) (n : ℕ) :
    Coeff.LinearAction (functions C).R (degree C n) where
  module U := module U n
  linear _ _ _ := rfl

def sheaf (C : Set X) (n : ℕ) : SheafOfModules.{0} (functions C).R :=
  (action C n).sheaf

def abelianIso (C : Set X) (n : ℕ) : (degree C n).sheaf ≅ under (sheaf C n) :=
  (action C n).iso

theorem restrict (i : V ≤ U) (a : H U n) :
    Oka.Transfer.rst (sheaf C n) i a = (degree C n).resHom (homOfLE i) a := rfl

end Center.Layer

end
end ANNS.ChapterIV.SmoothCurve
