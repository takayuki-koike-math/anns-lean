module

public import ANNSUedaBridge.TruncatedWeights

/-! # ANNS IV.3.7. Polynomial inclusion identifies the finite coefficient groups with the jet group -/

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

def parts (b : B.Pure 1) (h : P.IsUnitaryFlat) (l : PlaneCover P) (u : P.I → Torus)
    (p : Represents P a) (N : ℕ) :
    let _ := charted P b
    let _ := manifold P b
    Partial P u p N ≃ₗ[ℂ] (jets (center V) N).HOne := by
  let _ := charted P b
  let _ := manifold P b
  exact LinearEquiv.ofBijective ((truncate P b h l N).comp (assemble P h l u p N))
    (WeightSystem.quotient (insertClass P u h p l) (weight P b h l)
      (weight_insert P b h l u p) (weight_other P b h l u p) (insert_injective P u h p l)
      (truncate P b h l N) (truncation_kernel P b h l u p N)
      (weight_lift P b h l u p) (truncate_surjective P b h l N))

theorem parts_apply (N : ℕ) (x : Partial P u p N) :
    let _ := charted P b
    let _ := manifold P b
    parts P b h l u p N x = truncate P b h l N (assemble P h l u p N x) := by
  let _ := charted P b
  let _ := manifold P b
  rfl

theorem parts_eq (N : ℕ) (x : Partial P u p N) (y : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    parts P b h l u p N x = truncate P b h l N y ↔
      ∀ i : Fin (N+1),insertClass P u h p l i.val (x i) = weight P b h l i.val y := by
  let _ := charted P b
  let _ := manifold P b
  exact WeightSystem.same (insertClass P u h p l) (weight P b h l)
    (weight_insert P b h l u p) (weight_other P b h l u p)
    (truncate P b h l N) (truncation_kernel P b h l u p N) x y

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
