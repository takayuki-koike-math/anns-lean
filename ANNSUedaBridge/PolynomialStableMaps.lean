module

public import ANNSUedaBridge.PolynomialTopology
public import ANNSUedaBridge.PolynomialStability

/-! # ANNS IV.3.7. Stable coefficient maps and their continuous polynomial inverses -/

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

def stable (N : ℕ) (f : Bijective (readJet P b h l u p N)) :
    Germ P ≃L[ℂ] Partial P u p N where
  toLinearMap := readJet P b h l u p N
  invFun := assemble P h l u p N
  left_inv y := f.1 (readJet_assemble P b h l u p N (readJet P b h l u p N y))
  right_inv := readJet_assemble P b h l u p N
  continuous_toFun := readJet_continuous P b h l u p N
  continuous_invFun := assemble_continuous P h l u p N

theorem stable_apply (N : ℕ) (f : Bijective (readJet P b h l u p N))
    (i : ℕ) (x : HOne P (stageDisc i)) (k : Fin (N+1)) :
    stable P b h l u p N f (germ P i x) k = Line.coeff P u h (radial i) p l x k.val :=
  readJet_germ P b h l u p N i x k

theorem stable_inverse (N : ℕ) (f : Bijective (readJet P b h l u p N))
    (x : Partial P u p N) :
    (stable P b h l u p N f).symm x = ∑ i : Fin (N+1), insertClass P u h p l i.val (x i) :=
  WeightSystem.block_apply (insertClass P u h p l) N x

theorem stable_jet (N : ℕ) (f : Bijective (readJet P b h l u p N)) (y : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    partsTVS P b h l u p N (stable P b h l u p N f y) = truncate P b h l N y := by
  let _ := charted P b
  let _ := manifold P b
  exact (parts P b h l u p N).apply_symm_apply _

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
