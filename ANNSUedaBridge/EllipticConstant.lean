module

public import ANNSUedaBridge.ConstantCompletion
public import ANNSUedaBridge.DiscCompletion

/-! # ANNS IV.3.4. All finite and formal H¹ groups of a nontorsion bundle -/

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

variable (u : P.I → Torus) {a : Edges P.U Torus} (p : Represents P a)

variable [ConnectedSpace X] (k : Elliptic.CanonicalZero b)
variable (v : BaseBasis P l) {m : ℕ} (hm : 0 < m) (t : Trivializes P u m)
    (ord : addOrderOf (line P) = m)

open JetSystem

variable (hn : ¬ IsOfFinAddOrder (line P))

def constantJet :
    let _ := charted P b
    let _ := manifold P b
    ∀ μ,(jets (center V) μ).HOne ≃ₗ[ℂ] BaseOne B := by
  let _ := charted P b
  let _ := manifold P b
  exact fun μ => ((constantChart P b h l u p k v hn).finite μ).trans
    v.basis.symm.toLinearEquiv

theorem constantJet_apply (μ : ℕ) (x : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    constantJet P b h l u p k v hn μ (truncate P b h l μ x) = zeroTerm P u h p l x := by
  let _ := charted P b
  let _ := manifold P b
  exact (congrArg v.basis.symm
    ((constantChart P b h l u p k v hn).finite_apply μ x)).trans
      (v.basis.symm_apply_apply _)

def constantCompletion :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    (completed (center V)).HOne ≃L[ℂ] BaseOne B := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  exact ((constantChart P b h l u p k v hn).constantIso
    (reduced P b) (center_compact P) (fun _ _ => rfl)).trans v.basis.symm

theorem constantCompletion_apply (x : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    constantCompletion P b h l u p k v hn (formalMap P b h l x) =
      zeroTerm P u h p l x := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  exact (congrArg v.basis.symm ((constantChart P b h l u p k v hn).coordinate_formal 0 x)).trans
    (v.basis.symm_apply_apply _)

theorem constantCompletion_jet :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    ∀ (x : (completed (center V)).HOne) (μ : ℕ),
      constantJet P b h l u p k v hn μ (JetSystem.coefficient (center V) μ x) =
        constantCompletion P b h l u p k v hn x := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  dsimp only
  intro x μ
  exact congrArg v.basis.symm ((constantChart P b h l u p k v hn).same
    (fun _ _ => rfl) x μ)

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
