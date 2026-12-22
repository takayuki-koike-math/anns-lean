module

public import ANNSUedaBridge.BundleChartInverse
public import ANNSUedaBridge.BundleChartForward

/-! # ANNS IV.6.14. The adapted charts form a complex manifold in mathlib. -/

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

theorem change (x y : X) (p : ℂ × ℂ) (hx : p ∈ (chart P b x).target)
    (hy : (chart P b x).symm p ∈ (chart P b y).source) :
    AnalyticAt ℂ ((chart P b y) ∘ (chart P b x).symm) p := by
  have r := inverse P b ((chart P b x).map_target hx) (forward P b hy)
  rw [(chart P b x).right_inv hx] at r
  exact r

theorem manifold :
    let _ := charted P b
    IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V) := by
  let _ := charted P b
  apply isManifold_of_contDiffOn
  intro u v hu hv
  obtain ⟨x,rfl⟩ := (show u ∈ range (chart P b) from hu)
  obtain ⟨y,rfl⟩ := (show v ∈ range (chart P b) from hv)
  intro p hp
  have hx : p ∈ (chart P b x).target := hp.1.1
  have hy : (chart P b x).symm p ∈ (chart P b y).source := hp.1.2
  exact (change P b x y p hx hy).contDiffAt.contDiffWithinAt

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
