module

public import ANNSUedaBridge.PolynomialPrinciple

/-! # ANNS IV.3.2. The finite jet chart of the original line bundle -/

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
open JetSystem

def powerChart (b : B.Pure 1) (h : P.IsUnitaryFlat) (l : PlaneCover P)
    (u : P.I → Torus) (p : Represents P a) :
    let _ := charted P b
    let _ := manifold P b
    JetChart (center V) (Germ P) (Partial P u p) := by
  let _ := charted P b
  let _ := manifold P b
  let _ := Families.natural (center V)
  exact
    { analytic := (cohomology P b h l).toLinearMap
      read := readJet P b h l u p
      onto := truncate_surjective P b h l
      full := fun N x => ⟨_,readJet_assemble P b h l u p N x⟩
      detects := fun N x => (readJet_zero P b h l u p N x).symm }

theorem powerChart_compat (N : ℕ) (y : Germ P) (k : Fin (N+1)) :
    let _ := charted P b
    let _ := manifold P b
    (powerChart P b h l u p).read N y k =
      (powerChart P b h l u p).read k.val y (Fin.last k.val) := by
  let _ := charted P b
  let _ := manifold P b
  obtain ⟨i,x,rfl⟩ := generate P y
  exact (readJet_germ P b h l u p N i x k).trans
    (readJet_germ P b h l u p k.val i x (Fin.last k.val)).symm

theorem powerChart_finite (N : ℕ) (x : (Partial P u p N)) :
    let _ := charted P b
    let _ := manifold P b
    (powerChart P b h l u p).finite N (parts P b h l u p N x) = x := by
  let _ := charted P b
  let _ := manifold P b
  exact ((powerChart P b h l u p).finite_apply N (assemble P h l u p N x)).trans
    (readJet_assemble P b h l u p N x)

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
