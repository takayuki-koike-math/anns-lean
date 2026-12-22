module

public import ANNSUedaBridge.PolynomialEstimate
public import ANNSUedaBridge.PolynomialContinuity

/-! # ANNS IV.3.7. Polynomial classes in sheaf cohomology along the zero section -/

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

def polynomialAtCenter (b : B.Pure 1) (h : P.IsUnitaryFlat) (l : PlaneCover P)
    (u : P.I → Torus) (p : Represents P a) :
    let _ := charted P b
    let _ := manifold P b
    (⨁ n, Powers.Group P u p n) →ₗ[ℂ] (convergent (center V)).HOne := by
  let _ := charted P b
  let _ := manifold P b
  let _ := Families.natural (center V)
  exact (cohomology P b h l).toLinearMap.comp (polynomial P h l u p)

theorem proposition_3_7_injective :
    let _ := charted P b
    let _ := manifold P b
    Injective (polynomialAtCenter P b h l u p) := by
  let _ := charted P b
  let _ := manifold P b
  let _ := Families.natural (center V)
  exact (cohomology P b h l).injective.comp (polynomial_injective P b h l u p)

theorem atCenter_cycle (i n : ℕ) (z : Powers.rows P u p n) :
    let _ := charted P b
    let _ := manifold P b
    let _ := Families.natural (center V)
    polynomialAtCenter P b h l u p
      (DirectSum.lof ℂ ℕ (fun k => ↥(Powers.Group P u p k)) n (projection P u p l n z)) =
        cohomology P b h l (germ P i
          (firstClass P u h (radial i) p (cycle P u p (stageDisc i) z))) := by
  let _ := charted P b
  let _ := manifold P b
  let _ := Families.natural (center V)
  exact congrArg (cohomology P b h l)
    ((polynomial_single P h l u p n _).trans (insert_cycles P u h p l i z))

include h l in
theorem proposition_3_7_tail :
    let _ := charted P b
    let _ := manifold P b
    FiniteDimensional ℂ (convergent (center V)).HOne →
      ∀ᶠ n in atTop, Subsingleton (Powers.Group P u p n) := by
  let _ := charted P b
  let _ := manifold P b
  dsimp only
  intro f
  let _ := (finite_at_center P b h l).mp f
  exact finite_tail P b h l u p

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
