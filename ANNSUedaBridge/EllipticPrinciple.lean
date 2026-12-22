module

public import ANNSUedaBridge.LineBundleDilation
public import ANNSUedaBridge.LinearGermCriterion

/-! # ANNS IV.6.14. The formal principle for line bundles on the actual total space of a flat line bundle. -/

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

def cohomology (P : HolBundle.Presentation B V 1) (b : B.Pure 1) [Finite P.I]
    (h : P.IsUnitaryFlat) (l : PlaneCover P) :
    let _ := charted P b
    let _ := manifold P b
    let _ := Families.natural (center V)
    Germ P ≃L[ℂ] (convergent (center V)).HOne := by
  let _ := charted P b
  let _ := manifold P b
  exact germIso P h l (compatible P b) (reduced P b)

variable [ConnectedSpace X] (k : Elliptic.CanonicalZero b) (g : Good P.U)
include h l k g

/-- ANNS IV.6.14 for the total space of the line bundle, with its canonical
complex surface structure. No hypothesis about a dilation or the formal kernel. -/
theorem corollary_6_14 :
    let _ := charted P b
    let _ := manifold P b
    ANNS.ChapterIV.SmoothCurve.Line.FPLB (center V) ↔
      IsOfFinAddOrder (line P) ∨ (¬ IsOfFinAddOrder (line P) ∧ 0 < alpha P h) := by
  let _ := charted P b
  let _ := manifold P b
  exact formal_criterion P h l (compatible P b) (reduced P b) k g (dilation P b)

theorem hausdorff :
    let _ := charted P b
    let _ := manifold P b
    @T2Space (convergent (center V)).HOne (Families.natural (center V)) ↔
      IsOfFinAddOrder (line P) ∨ (¬ IsOfFinAddOrder (line P) ∧ 0 < alpha P h) := by
  let _ := charted P b
  let _ := manifold P b
  exact separated_criterion P h l (compatible P b) (reduced P b) k g

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
