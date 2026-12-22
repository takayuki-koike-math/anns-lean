module

public import ANNSUedaBridge.FormalSeriesRange

/-! # ANNS IV.3.4. A simultaneous statement for a line bundle of order m -/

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

variable [ConnectedSpace X] (k : Elliptic.CanonicalZero b) (g : Good P.U)

include k g in
/-- IV.3.4, torsion case. The auxiliary choices can be made from the
hypotheses of the example. The coefficient maps use a single trivialization
simultaneously for every degree. -/
theorem example_3_4_torsion {m : ℕ} (hm : 0 < m) (ord : addOrderOf (line P) = m) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    let r := formalMap P b h l
    ∃ (a : PowerGerm.O hm ≃L[ℂ] Germ P)
      (e : (completed (center V)).HOne ≃L[ℂ] (ℕ → ℂ))
      (j : ∀ μ,(jets (center V) μ).HOne ≃ₗ[ℂ] PowerGerm.Block m μ),
      (∀ y,e (r (a y)) = PowerGerm.formal hm y) ∧
      (∀ μ y,j μ (truncate P b h l μ (a y)) =
        PowerGerm.trim m μ (PowerGerm.formal hm y)) ∧
      (∀ x μ,PowerGerm.trim m μ (e x) = j μ (JetSystem.coefficient (center V) μ x)) ∧
      Injective r ∧ DenseRange r ∧ e.symm PowerGerm.factorial ∉ range r ∧
        ¬ Topology.IsEmbedding r := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  obtain ⟨a,p⟩ := Line.represents h
  obtain ⟨u,t⟩ := trivialization h (Sharp.connected_patch g) hm ord
  let v := (base_basis P l k).some
  exact ⟨LinearTube.seriesIso P u l v hm t h ord k,
    torsionCompletion P b h l u p k v hm t ord,
    torsionJet P b h l u p k v hm t ord,
    formula_288_commutes P b h l u p k v hm t ord,
    formula_288_truncates P b h l u p k v hm t ord,
    torsionCompletion_trim P b h l u p k v hm t ord,
    formula_288_range P b h l u p k v hm t ord⟩

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
