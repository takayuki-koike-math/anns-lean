module

public import ANNSUedaBridge.ConstantFormalPrinciple
public import ANNSUedaBridge.CriticalCompletion

/-! # ANNS IV.3.4. Onto maps of the two nontorsion types -/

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

set_option maxHeartbeats 215000
include k in
theorem onto_of_infinite (o : ¬ IsOfFinAddOrder (line P)) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    Surjective (formalMap P b h l) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  obtain ⟨a,p⟩ := Line.represents h
  exact (baseSection_right P b h l 0 p k (base_basis P l k).some o).surjective

include g in
theorem not_injective_of_zero (o : ¬ IsOfFinAddOrder (line P)) (e : alpha P h = 0) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    ¬ Injective (formalMap P b h l) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  obtain ⟨a,p⟩ := Line.represents h
  obtain ⟨t,z,w,_⟩ := formula_245 P b h l p g o e
  exact fun i => z (i (w.trans (map_zero (formalMap P b h l)).symm))

include k in
theorem embedding_of_positive (o : ¬ IsOfFinAddOrder (line P)) (e : 0 < alpha P h) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    Topology.IsEmbedding (formalMap P b h l) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  obtain ⟨a,p⟩ := Line.represents h
  let u := positiveIso P b h l 0 p k (base_basis P l k).some o e
  have j : ⇑u = ⇑(formalMap P b h l) :=
    funext (positiveIso_apply P b h l 0 p k (base_basis P l k).some o e)
  exact (congrArg Topology.IsEmbedding j).mp u.toHomeomorph.isEmbedding

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
