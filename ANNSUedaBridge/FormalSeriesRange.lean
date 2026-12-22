module

public import ANNSUedaBridge.EllipticSeries
public import ANNSUedaBridge.FactorialTransport

/-! # ANNS IV.3.4. Equation (288) on actual sheaf cohomology, including its image and topology -/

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

theorem formula_288_commutes (y : PowerGerm.O hm) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    torsionCompletion P b h l u p k v hm t ord
        (formalMap P b h l (LinearTube.seriesIso P u l v hm t h ord k y)) =
      PowerGerm.formal hm y := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  exact (torsionCompletion_apply P b h l u p k v hm t ord _).trans
    (formula_288_apply P u h l v hm t ord k y)

theorem formula_288_truncates (μ : ℕ) (y : PowerGerm.O hm) :
    let _ := charted P b
    let _ := manifold P b
    torsionJet P b h l u p k v hm t ord μ
        (truncate P b h l μ (LinearTube.seriesIso P u l v hm t h ord k y)) =
      PowerGerm.trim m μ (PowerGerm.formal hm y) := by
  let _ := charted P b
  let _ := manifold P b
  exact (torsionJet_apply P b h l u p k v hm t ord μ _).trans
    (congrArg (PowerGerm.trim m μ) (formula_288_apply P u h l v hm t ord k y))

theorem formula_288_range :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    let r := formalMap P b h l
    let e := torsionCompletion P b h l u p k v hm t ord
    Injective r ∧ DenseRange r ∧ e.symm PowerGerm.factorial ∉ range r ∧
      ¬ Topology.IsEmbedding r := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  exact PowerGerm.transport_288 hm (LinearTube.seriesIso P u l v hm t h ord k)
    (torsionCompletion P b h l u p k v hm t ord) (formalMap P b h l)
    (formula_288_commutes P b h l u p k v hm t ord)

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
