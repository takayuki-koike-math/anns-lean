module

public import ANNSUedaBridge.PolynomialClasses
public import ANNSUedaBridge.PolynomialQuotient

/-! # ANNS IV.3.7. Truncation kernels detected by polynomial projections -/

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

theorem weight_lift (y : Germ P) (n : ℕ) :
    ∃ v : Powers.Group P u p n, weight P b h l n y = insertClass P u h p l n v := by
  obtain ⟨i,x,rfl⟩ := generate P y
  exact ⟨_,weight_germ P b h l u p i n x⟩

abbrev Partial (N : ℕ) := ∀ k : Fin (N+1), ↥(Powers.Group P u p k.val)

omit [Finite P.I] in
theorem part_finite (N : ℕ) : FiniteDimensional ℂ (Partial P u p N) := by
  let _ : ∀ k : Fin (N+1), FiniteDimensional ℂ (Powers.Group P u p k.val) :=
    fun k => Powers.finite P u p k.val
  unfold Partial
  infer_instance

def assemble (h : P.IsUnitaryFlat) (l : PlaneCover P) (u : P.I → Torus)
    (p : Represents P a) (N : ℕ) : Partial P u p N →ₗ[ℂ] Germ P :=
  WeightSystem.block (insertClass P u h p l) N

theorem read_partial (N : ℕ) (x : Partial P u p N) (i : Fin (N+1)) :
    weight P b h l i.val (assemble P h l u p N x) = insertClass P u h p l i.val (x i) :=
  WeightSystem.read_block _ _ (weight_insert P b h l u p) (weight_other P b h l u p) N x i

include u p in
theorem truncation_kernel (N : ℕ) (y : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    truncate P b h l N y = 0 ↔ ∀ n, n ≤ N → weight P b h l n y = 0 := by
  let _ := charted P b
  let _ := manifold P b
  obtain ⟨i,x,rfl⟩ := generate P y
  refine (truncate_iff P b h l u p N i x).trans ?_
  refine forall_congr' fun n => forall_congr' fun _ => ?_
  rw [weight_germ P b h l u p,map_eq_zero_iff _ (insert_injective P u h p l n)]

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
