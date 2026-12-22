module

public import ANNSUedaBridge.TruncatedPolynomial

/-! # ANNS IV.3.7. The inverse actually extracts the Laurent coefficients of any representative -/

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

def readJet (b : B.Pure 1) (h : P.IsUnitaryFlat) (l : PlaneCover P)
    (u : P.I → Torus) (p : Represents P a) (N : ℕ) :
    Germ P →ₗ[ℂ] Partial P u p N := by
  let _ := charted P b
  let _ := manifold P b
  exact (parts P b h l u p N).symm.toLinearMap.comp (truncate P b h l N)

theorem readJet_weight (N : ℕ) (y : Germ P) (k : Fin (N+1)) :
    insertClass P u h p l k.val (readJet P b h l u p N y k) = weight P b h l k.val y := by
  let _ := charted P b
  let _ := manifold P b
  exact ((parts_eq P b h l u p N _ y).mp
    ((parts P b h l u p N).apply_symm_apply _)) k

theorem readJet_germ (N i : ℕ) (x : HOne P (stageDisc i)) (k : Fin (N+1)) :
    readJet P b h l u p N (germ P i x) k =
      Line.coeff P u h (radial i) p l x k.val := by
  apply insert_injective P u h p l k.val
  rw [readJet_weight,weight_germ P b h l u p]

theorem readJet_polynomial (N : ℕ) (x : ⨁ k, Powers.Group P u p k) (k : Fin (N+1)) :
    readJet P b h l u p N (polynomial P h l u p x) k = x k.val := by
  apply insert_injective P u h p l k.val
  rw [readJet_weight,polynomial_weight P b h l u p]

theorem readJet_assemble (N : ℕ) (x : Partial P u p N) :
    readJet P b h l u p N (assemble P h l u p N x) = x := by
  funext k
  apply insert_injective P u h p l k.val
  rw [readJet_weight,read_partial]

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
