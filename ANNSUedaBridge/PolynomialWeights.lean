module

public import ANNSUedaBridge.TwistedReading
public import ANNSUedaBridge.AllModes

/-! # ANNS IV.3.7. Homogeneous projections on the analytic group and twisted coefficients -/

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

def weight (b : B.Pure 1) (h : P.IsUnitaryFlat) (l : PlaneCover P) (n : ℕ) :
    Germ P →+ Germ P := by
  let _ := charted P b
  let _ := manifold P b
  let _ := Families.natural (center V)
  let e := cohomology P b h l
  exact e.symm.toLinearMap.toAddMonoidHom.comp (((dilation P b).mode n).comp
    e.toLinearMap.toAddMonoidHom)

theorem weight_germ (i n : ℕ) (x : HOne P (stageDisc i)) :
    weight P b h l n (germ P i x) =
      insertClass P u h p l n (Line.coeff P u h (radial i) p l x n) := by
  let _ := charted P b
  let _ := manifold P b
  let _ := Families.natural (center V)
  let e := cohomology P b h l
  obtain ⟨F,c,rfl⟩ := formula P u h (radial i) p l x
  rw [coeff_formula,insert_at P u h p l i,extend_coeff]
  exact (congrArg e.symm
    (Monomial.mode_piece P u h p l (compatible P b) (dilation P b)
      (fun t y => rfl) (reduced P b) i n c)).trans (e.symm_apply_apply _)

theorem weight_insert (n : ℕ) (x : Powers.Group P u p n) :
    weight P b h l n (insertClass P u h p l n x) = insertClass P u h p l n x := by
  conv => lhs; rw [insert_at P u h p l 0]
  rw [weight_germ P b h l u p,recover]

theorem weight_other (n m : ℕ) (x : Powers.Group P u p n) (e : m ≠ n) :
    weight P b h l m (insertClass P u h p l n x) = 0 := by
  rw [insert_at P u h p l 0,weight_germ P b h l u p,vanish_other P u h (radial 0) p l x e,
    map_zero]

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
