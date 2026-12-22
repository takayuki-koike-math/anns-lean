module

public import ANNSUedaBridge.BlockHomeomorphism
public import ANNSUedaBridge.DiscCompletion

/-! # ANNS IV.3.4. The isomorphism with formal series and all truncations in (288) -/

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

def torsionJet (μ : ℕ) :
    let _ := charted P b
    let _ := manifold P b
    (jets (center V) μ).HOne ≃ₗ[ℂ] PowerGerm.Block m μ := by
  let _ := charted P b
  let _ := manifold P b
  exact (periodicChart P b h l u k p v hm t ord).finite μ

theorem torsionJet_apply (μ : ℕ) (x : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    torsionJet P b h l u p k v hm t ord μ (truncate P b h l μ x) =
      block P u l v hm t h ord k μ x := by
  let _ := charted P b
  let _ := manifold P b
  exact (periodicChart P b h l u k p v hm t ord).finite_apply μ x

def torsionCompletion :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    (completed (center V)).HOne ≃L[ℂ] (ℕ → ℂ) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  exact (periodicChart P b h l u k p v hm t ord).seriesIso hm
    (formula_288 P u l v hm t h ord k).toLinearMap (fun _ _ => rfl)
    (reduced P b) (center_compact P)

theorem torsionCompletion_apply (x : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    torsionCompletion P b h l u p k v hm t ord (formalMap P b h l x) =
      formula_288 P u l v hm t h ord k x := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  exact (periodicChart P b h l u k p v hm t ord).series_formal hm
    (formula_288 P u l v hm t h ord k).toLinearMap (fun _ _ => rfl) x

theorem torsionCompletion_trim :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    ∀ (x : (completed (center V)).HOne) (μ : ℕ),
      PowerGerm.trim m μ (torsionCompletion P b h l u p k v hm t ord x) =
        torsionJet P b h l u p k v hm t ord μ (JetSystem.coefficient (center V) μ x) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  exact (periodicChart P b h l u k p v hm t ord).trim_series hm
    (formula_288 P u l v hm t h ord k).toLinearMap (fun _ _ => rfl)

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
