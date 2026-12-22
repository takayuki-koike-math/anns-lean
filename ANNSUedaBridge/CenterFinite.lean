module

public import ANNSUedaBridge.LayerExact

/-! # ANNS IV.6.13. Finite H⁰ and H¹ of all jets of a compact center in a smooth surface. -/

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
variable [T2Space X] (A : Cover C J Ω) (h : interior C = ∅) (hc : IsCompact C)
include A h hc

theorem finiteHOne (n : ℕ) : FiniteDimensional ℂ (jets C n).HOne := by
  induction n with
  | zero => exact finite_reduced A hc
  | succ n ih =>
    let _ := Layer.finiteH A h hc n
    refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker (Layer.cutLinear C n) ?_ ?_⟩
    · exact IsNoetherian.noetherian _
    rw [top_inf_eq,← Layer.range_eq_ker]
    exact Module.Finite.iff_fg.mp inferInstance

theorem finiteHZero (n : ℕ) : FiniteDimensional ℂ (Line.GlobalJet.Space C n) := by
  induction n with
  | zero => exact finite_functions A hc
  | succ n ih =>
    have ht := Module.Finite.iff_fg.mp (Layer.finite_sections A h hc n)
    rw [Line.GlobalJet.layer_succ] at ht
    refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker (Line.GlobalJet.down C (Nat.le_succ n)) ?_ ?_⟩
    · exact IsNoetherian.noetherian _
    simpa only [top_inf_eq] using ht

end Center

end
end ANNS.ChapterIV.SmoothCurve
