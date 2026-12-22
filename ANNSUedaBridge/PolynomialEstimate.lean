module

public import ANNSUedaBridge.PolynomialStability
public import ANNSUedaBridge.MetricCriterion

/-! # ANNS IV.3.7. The exponential criterion for analytic cohomology in degree one -/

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

open Best JetSystem
variable [ConnectedSpace X] (g : Good P.U)

include b h l g in
theorem criterion_3_7 :
    FiniteDimensional ℂ (Germ P) ↔
      (∀ᶠ n in atTop, Subsingleton (Powers.Group P u p n)) ∧
        Exponential (Best.Flat.C B a) := by
  let _ := charted P b
  let _ := manifold P b
  refine (finite_criterion P b h l u p).trans (and_congr_right fun _ => ?_)
  exact (surface_injective P b h l g).trans (growth_criterion P h g p).symm

omit [ConnectedSpace X] in
include h l in
theorem finite_at_center :
    let _ := charted P b
    let _ := manifold P b
    FiniteDimensional ℂ (convergent (center V)).HOne ↔ FiniteDimensional ℂ (Germ P) := by
  let _ := charted P b
  let _ := manifold P b
  let _ := Families.natural (center V)
  let e := cohomology P b h l
  constructor
  · intro f
    exact FiniteDimensional.of_injective e.toLinearMap e.injective
  intro f
  exact FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective

include h l g in
/-- IV.3.7, last assertion on a compact connected Riemann surface. Both
the analytic group and all the groups of the coefficient sheaves are derived H¹. -/
theorem proposition_3_7_criterion :
    let _ := charted P b
    let _ := manifold P b
    FiniteDimensional ℂ (convergent (center V)).HOne ↔
      (∀ᶠ n in atTop, Subsingleton (Powers.Group P u p n)) ∧
        Exponential (Best.Flat.C B a) := by
  let _ := charted P b
  let _ := manifold P b
  exact (finite_at_center P b h l).trans (criterion_3_7 P b h l u p g)

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
