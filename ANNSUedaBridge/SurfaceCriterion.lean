module

public import ANNSUedaBridge.AllModes

/-! # ANNS IV.3.5–9. The Hausdorff and formal criteria without a genus restriction -/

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

theorem analytic_injectivity :
    let _ := charted P b
    let _ := manifold P b
    Injective (rhoHat (center V)) ↔ Injective (formalMap P b h l) := by
  let _ := charted P b
  let _ := manifold P b
  let _ := Families.natural (center V)
  let e := cohomology P b h l
  dsimp only
  constructor
  · exact fun f => f.comp e.injective
  intro f x y t
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  exact congrArg e (f t)

theorem hausdorff_iff_injective :
    let _ := charted P b
    let _ := manifold P b
    @T2Space (convergent (center V)).HOne (Families.natural (center V)) ↔
      Injective (formalMap P b h l) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  exact ((dilation P b).formal_injectivity (reduced P b) (center_compact P)).trans
    (analytic_injectivity P b h l)

variable [ConnectedSpace X] (g : Good P.U) (o : ¬ IsOfFinAddOrder (line P))
include g o

theorem remark_3_8_injective :
    let _ := charted P b
    let _ := manifold P b
    Injective (formalMap P b h l) ↔ 0 < alpha P h := by
  let _ := charted P b
  let _ := manifold P b
  refine ⟨fun i => ?_,injective_of_positive P b h l o⟩
  exact (alpha_bounds P h o).1.lt_of_ne fun e =>
    not_injective_of_zero P b h l g o e.symm i

include l in
/-- IV.3.8 for any compact connected Riemann surface. The topology is
the one on cohomology of the sheaf of convergent germs along the zero section. -/
theorem remark_3_8 :
    let _ := charted P b
    let _ := manifold P b
    @T2Space (convergent (center V)).HOne (Families.natural (center V)) ↔
      0 < alpha P h := by
  let _ := charted P b
  let _ := manifold P b
  exact (hausdorff_iff_injective P b h l).trans (remark_3_8_injective P b h l g o)

include l in
theorem corollary_6_14_infinite :
    let _ := charted P b
    let _ := manifold P b
    ANNS.ChapterIV.SmoothCurve.Line.FPLB (center V) ↔ 0 < alpha P h := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  exact ((dilation P b).corollary_6_14 (reduced P b) (center_compact P)).trans
    (remark_3_8 P b h l g o)

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
