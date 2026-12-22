module

public import ANNSUedaBridge.CenterFinite
public import ANNSUedaBridge.KernelCriteria

/-! # ANNS IV.6.13. Apply the local equation theorem to every compact reduced curve. -/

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


open Line.InfinitesimalLayer
namespace Center
set_option Elab.async false
set_option maxHeartbeats 420000
variable {J : Type} {Ω : Set X} {U V : Opens C} {m n : ℕ}


open Oka.Grauert Oka.Stein Oka.Grauert.Serre
open ANNS.ChapterIV.GermCohomology Logarithmic
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext

open scoped Center.Layer Line.GlobalJet

open AnalyticPicard
variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
include hr hc

omit hc in
theorem no_interior : interior C = ∅ :=
  reduced_curve_empty_interior C hr (Manuscript.surfaceCartanCore_from_anns X).cartier
    (Manuscript.surfaceCartanCore_from_anns X).reduced

theorem reduced_finiteHOne (n : ℕ) : FiniteDimensional ℂ (jets C n).HOne :=
  finiteHOne (classicalDefiningCover C hr (Manuscript.surfaceCartanCore_from_anns X).cartier)
    (no_interior hr) hc n

theorem reduced_finiteHZero (n : ℕ) : FiniteDimensional ℂ (Line.GlobalJet.Space C n) :=
  finiteHZero (classicalDefiningCover C hr (Manuscript.surfaceCartanCore_from_anns X).cartier)
    (no_interior hr) hc n

end Center

end
end ANNS.ChapterIV.SmoothCurve
