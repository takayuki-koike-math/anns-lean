module

public import ANNSUedaBridge.FormalAlternatives
public import ANNSUedaBridge.TorsionMapProperties
public import ANNSUedaBridge.NonperiodicMapProperties

/-! # ANNS IV.3.4. The three cases for the actual analytic-to-formal map -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
open Ueda Ueda.Geometry
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff
open ComplexGeometry.Atlas
variable (b : B.Pure 1)
namespace LinearModel

local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic AnalyticPicard
open OrderedCech.TopologicalComparison
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [Finite P.I]
  (h : P.IsUnitaryFlat) (l : PlaneCover P)

open scoped ANNS.ChapterIV.SmoothCurve.Logarithmic
open ANNS.ChapterIV.SmoothCurve.Line.InfinitesimalLayer

open JetSystem

variable [ConnectedSpace X] (k : Elliptic.CanonicalZero b) (g : Good P.U)



set_option maxHeartbeats 100000
include k g in
/-- Example IV.3.4. Surjectivity detects infinite order. -/
theorem example_3_4 :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    Surjective (formalMap P b h l) ↔ ¬ IsOfFinAddOrder (line P) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  exact ⟨fun s o => (torsion_properties P b h l k g o).2.2.1 s,
    fun o => onto_of_infinite P b h l k o⟩

include k g in
theorem example_3_4_injective :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    Injective (formalMap P b h l) ↔ IsOfFinAddOrder (line P) ∨ 0 < alpha P h := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  by_cases o : IsOfFinAddOrder (line P)
  · exact iff_of_true (torsion_properties P b h l k g o).1 (Or.inl o)
  rcases (alpha_bounds P h o).1.eq_or_lt with e|e
  · exact iff_of_false (not_injective_of_zero P b h l g o e.symm)
      (fun a => a.elim o e.not_lt)
  exact iff_of_true (embedding_of_positive P b h l k o e).injective (Or.inr e)

include k g in
theorem example_3_4_embedding :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    IsEmbedding (formalMap P b h l) ↔ ¬ IsOfFinAddOrder (line P) ∧ 0 < alpha P h := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  refine ⟨fun i => ?_,fun o => embedding_of_positive P b h l k o.1 o.2⟩
  have o : ¬ IsOfFinAddOrder (line P) := fun t => (torsion_properties P b h l k g t).2.2.2 i
  exact ⟨o,((example_3_4_injective P b h l k g).mp i.injective).resolve_left o⟩

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
