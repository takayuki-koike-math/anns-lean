module

public import ANNSUedaBridge.EllipticCoordinates
public import ANNSUedaBridge.CompletionKernel
public import ANNSUedaBridge.JetLimitTopology

/-! # ANNS IV.3.4. The map into cohomology of the completed structure sheaf -/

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

/-- The map in IV.3.4 from the analytic germ on discs to first cohomology of
the completed sheaf, with the uniformity transported from (283). -/
def formalMap :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    Germ P →L[ℂ] (completed (center V)).HOne := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := Families.natural (center V)
  let _ := projectiveUniform (reduced P b) (center_compact P)
  exact ⟨(linearRho (center V)).comp (cohomology P b h l).toLinearMap,
    (rho_continuous (reduced P b) (center_compact P)).comp (cohomology P b h l).continuous⟩

theorem formalMap_jet (μ : ℕ) (x : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    JetSystem.coefficient (center V) μ (formalMap P b h l x) = truncate P b h l μ x := by
  let _ := charted P b
  let _ := manifold P b
  exact coefficient_rhoHat (cohomology P b h l x) μ

theorem formalMap_kernel (x : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    formalMap P b h l x = 0 ↔ x ∈ closure ({0} : Set (Germ P)) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := Families.natural (center V)
  let e := cohomology P b h l
  change e x ∈ ((rhoHat (center V)).ker : Set (convergent (center V)).HOne) ↔ _
  have f := (dilation P b).formal_kernel (reduced P b) (center_compact P)
  dsimp only at f
  rw [f]
  constructor
  · intro hx
    have z := MapsTo.closure (f:=e.symm)
      (s:=({0} : Set (convergent (center V)).HOne)) (t:={0})
      (fun _ H => (congrArg e.symm (mem_singleton_iff.mp H)).trans (map_zero e.symm))
      e.symm.continuous hx
    rwa [e.symm_apply_apply] at z
  intro hx
  exact MapsTo.closure (f:=e) (s:=({0} : Set (Germ P))) (t:={0})
    (fun _ H => (congrArg e (mem_singleton_iff.mp H)).trans (map_zero e)) e.continuous hx

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
