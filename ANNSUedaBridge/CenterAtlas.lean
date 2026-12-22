module

public import ANNSUedaBridge.CenterPresentation
public import Oka.FiniteModelAtlas

/-! # ANNS IV.6.13. An Oka atlas on the compact center with its actual reduced sheaf. -/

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


open Oka.Stein
open Oka.AnalyticSheaf (in_coordinates holNear_of_open chart_inverse_tendsto)

variable (p : C)

theorem localEmbeddings (A : Cover C J Ω) : Oka.Grauert.LocalEmbeddings (functions C) := by
  intro x
  let e : (Fin 2 → ℂ) ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  exact ⟨window x,mem_chart_source _ _,2,_,Oka.Grauert.presentation_equiv (presentation x A) e.symm⟩

theorem atlas [T2Space X] (A : Cover C J Ω) (hc : IsCompact C) : Oka.Grauert.Atlas (functions C) := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hc
  exact (localEmbeddings A).atlas

end Center

end
end ANNS.ChapterIV.SmoothCurve
