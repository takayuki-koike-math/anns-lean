module

public import ANNSUedaBridge.TaylorSection
public import ANNSUedaBridge.LinearAxis
public import ANNSUedaBridge.EllipticPrinciple

/-! # ANNS IV.3.4. Restriction to genuine finite neighborhoods is surjective -/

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

/-- Restriction from the analytic direct limit to the H¹ of the nth
thickening of the zero section. -/
def truncate (n : ℕ) :
    let _ := charted P b
    let _ := manifold P b
    Germ P →ₗ[ℂ] (jets (center V) n).HOne := by
  let _ := charted P b
  let _ := manifold P b
  let _ := Families.natural (center V)
  exact (linearRestriction (center V) n).comp (cohomology P b h l).toLinearMap

theorem truncate_surjective (n : ℕ) :
    let _ := charted P b
    let _ := manifold P b
    Surjective (truncate P b h l n) := by
  let _ := charted P b
  let _ := manifold P b
  let _ := Families.natural (center V)
  exact ((split P b).surjective n).comp (cohomology P b h l).surjective

theorem truncate_apply (n i : ℕ) (v : (cycleStages P).E i) :
    let _ := charted P b
    let _ := manifold P b
    truncate P b h l n (germ P i (projectAt P i v)) =
      (panels P i).toJet n (compare P (compatible P b) i v) := by
  let _ := charted P b
  let _ := manifold P b
  exact congrArg (linearRestriction (center V) n)
    (germIso_apply P h l (compatible P b) (reduced P b) i v)

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
