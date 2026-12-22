module

public import ANNSUedaBridge.ReadingJets

/-! # ANNS IV.3.7. Continuity into the finite product with the coefficient groups' module topologies -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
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

variable (u : P.I → Torus) {a : Edges P.U Torus} (p : Represents P a)

open Powers
variable {n m : ℕ}
open scoped DirectSum

theorem readJet_continuous (N : ℕ) : Continuous (readJet P b h l u p N) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := Families.natural (center V)
  let c := Panels.coordinates (reduced P b) (center_compact P) N
  let f := (c.symm.trans (parts P b h l u p N).symm).toLinearMap
  have h₀ := Families.continuous_matrix (id : Panels (center V) → Panels (center V))
    (reduced P b) (center_compact P) N
  have h₁ := h₀.comp (cohomology P b h l).continuous
  refine (f.continuous_of_finiteDimensional.comp h₁).congr fun x => ?_
  exact congrArg (parts P b h l u p N).symm (c.symm_apply_apply _)

omit [Finite P.I] in
theorem partial_separated (N : ℕ) : T2Space (Partial P u p N) := by
  let _ : ∀ k : Fin (N+1), FiniteDimensional ℂ (Powers.Group P u p k.val) :=
    fun k => Powers.finite P u p k.val
  unfold Partial
  infer_instance

omit [Finite P.I] in
theorem assemble_continuous (N : ℕ) : Continuous (assemble P h l u p N) := by
  let _ := part_finite P u p N
  let _ := partial_separated P u p N
  exact (assemble P h l u p N).continuous_of_finiteDimensional

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
