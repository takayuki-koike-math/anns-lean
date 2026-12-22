module

public import ANNSUedaBridge.PolynomialContinuity

/-! # ANNS IV.3.7. Finite jet isomorphisms with the usual finite-dimensional topology -/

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

def moduleEquiv {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] (e : E ≃ₗ[ℂ] F) :
    let _ := moduleTopology ℂ F
    E ≃L[ℂ] F := by
  let _ := moduleTopology ℂ F
  let _ : IsModuleTopology ℂ F := ⟨rfl⟩
  let _ := IsModuleTopology.toContinuousAdd ℂ F
  let _ : ContinuousNeg F := ⟨by
    exact ((continuous_id (X := F)).const_smul (-1 : ℂ)).congr fun x => neg_one_smul ℂ x⟩
  let _ : IsTopologicalAddGroup F := {}
  let _ := e.finiteDimensional
  let _ := CartanSerre.module_hausdorff F
  exact e.toContinuousLinearEquiv

def partsTVS (b : B.Pure 1) (h : P.IsUnitaryFlat) (l : PlaneCover P) (u : P.I → Torus)
    (p : Represents P a) (N : ℕ) :
    let _ := charted P b
    let _ := manifold P b
    let _ := moduleTopology ℂ (jets (center V) N).HOne
    Partial P u p N ≃L[ℂ] (jets (center V) N).HOne := by
  let _ := charted P b
  let _ := manifold P b
  let _ := part_finite P u p N
  let _ := partial_separated P u p N
  exact moduleEquiv (parts P b h l u p N)

theorem partsTVS_apply (N : ℕ) (x : Partial P u p N) :
    let _ := charted P b
    let _ := manifold P b
    partsTVS P b h l u p N x = truncate P b h l N (assemble P h l u p N x) := by
  let _ := charted P b
  let _ := manifold P b
  rfl

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
