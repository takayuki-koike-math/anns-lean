module

public import ANNSUedaBridge.EllipticConstant

/-! # ANNS IV.3.4. A continuous splitting and the asymptotically positive case -/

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

/-- Pullback from the base curve gives a continuous section even when
the analytic space is non-Hausdorff. -/
def baseSection :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    (completed (center V)).HOne →L[ℂ] Germ P := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  let a : BaseOne B →L[ℂ] Germ P :=
    ⟨liftBase P l,(LinearTube.split P u h p l k).2.2.1⟩
  exact a.comp (constantCompletion P b h l u p k v hn).toContinuousLinearMap

theorem baseSection_right :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    RightInverse (baseSection P b h l u p k v hn) (formalMap P b h l) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  dsimp only
  intro x
  let e := constantCompletion P b h l u p k v hn
  apply e.injective
  exact (constantCompletion_apply P b h l u p k v hn _).trans
    (left_inv P u h p l (e x))

def positiveIso (hp : 0 < alpha P h) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    Germ P ≃L[ℂ] (completed (center V)).HOne := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  exact (formula_280 P u h p l k hn hp).symm.trans
    (constantCompletion P b h l u p k v hn).symm

theorem positiveIso_apply (hp : 0 < alpha P h) (x : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    positiveIso P b h l u p k v hn hp x = formalMap P b h l x := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  exact (constantCompletion P b h l u p k v hn).symm_apply_eq.mpr
    (constantCompletion_apply P b h l u p k v hn x).symm

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
