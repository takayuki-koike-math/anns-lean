module

public import ANNSUedaBridge.PolynomialWeights
public import ANNSUedaBridge.PolynomialBlock

/-! # ANNS IV.3.7. Injection of the direct sum by polynomial representatives -/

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

def polynomial (h : P.IsUnitaryFlat) (l : PlaneCover P) (u : P.I → Torus)
    (p : Represents P a) : (⨁ n, Powers.Group P u p n) →ₗ[ℂ] Germ P :=
  WeightSystem.realize (insertClass P u h p l)

omit [CompactSpace X] [Finite P.I] in
theorem polynomial_single (n : ℕ) (x : Powers.Group P u p n) :
    polynomial P h l u p (DirectSum.lof ℂ ℕ (fun i => ↥(Powers.Group P u p i)) n x) =
      insertClass P u h p l n x :=
  WeightSystem.realize_single (insertClass P u h p l) n x

theorem polynomial_weight (n : ℕ) (x : ⨁ k, Powers.Group P u p k) :
    weight P b h l n (polynomial P h l u p x) = insertClass P u h p l n (x n) :=
  WeightSystem.read _ _ (weight_insert P b h l u p) (weight_other P b h l u p) n x

include b in
theorem polynomial_injective : Injective (polynomial P h l u p) :=
  WeightSystem.independent _ _ (weight_insert P b h l u p) (weight_other P b h l u p)
    (insert_injective P u h p l)

include b h l in
theorem finite_tail [FiniteDimensional ℂ (Germ P)] :
    ∀ᶠ n in atTop, Subsingleton (Powers.Group P u p n) :=
  WeightSystem.tail_of_injective (insertClass P u h p l) (polynomial_injective P b h l u p)

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
