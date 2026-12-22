module

public import ANNSUedaBridge.BundleSurfaceAtlas
public import ANNSUedaBridge.InteriorStein

/-! # ANNS IV.6.14. Agreement of scalar holomorphic germs in the ANNS and manifold atlases. -/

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

theorem compatible :
    let _ := charted P b
    SurfaceMatch P.total := by
  let _ := charted P b
  let _ := manifold P b
  dsimp only
  intro f z
  let c := chartAt (ℂ × ℂ) z
  have hz : z ∈ c.source := mem_chart_source _ _
  constructor
  · intro h
    have a : AnalyticAt ℂ (f ∘ c.symm) (c z) := inverse P b (mem P b z) h
    have h1 : ContMDiffAt I₂ 𝓘(ℂ) ∞ (f ∘ c.symm) (c z) :=
      contMDiffAt_iff_contDiffAt.mpr a.contDiffAt
    have h2 : ContMDiffOn I₂ I₂ ∞ c c.source := contMDiffOn_chart
    apply (h1.comp z (h2.contMDiffAt (c.open_source.mem_nhds hz))).congr_of_eventuallyEq
    filter_upwards [c.eventually_left_inverse hz] with y hy
    exact congrArg f hy.symm
  intro h
  have h1 : ContMDiffOn I₂ I₂ ∞ c.symm c.target := contMDiffOn_chart_symm
  have h2 : ContMDiffAt I₂ 𝓘(ℂ) ∞ f (c.symm (c z)) := by rw [c.left_inv hz]; exact h
  have t : ContDiffAt ℂ 1 (f ∘ c.symm) (c z) :=
    (contMDiffAt_iff_contDiffAt.mp (h2.comp (c z)
      (h1.contMDiffAt (c.open_target.mem_nhds (c.map_source hz))))).of_le (by simp)
  apply detects P b (mem P b z)
  obtain ⟨U,hu,ho,hz'⟩ := mem_nhds_iff.mp (t.eventually (by simp))
  have h3 : DifferentiableOn ℂ (f ∘ c.symm) U := fun x hx =>
    (show ContDiffAt ℂ 1 (f ∘ c.symm) x from hu hx).differentiableAt (by simp)
      |>.differentiableWithinAt
  exact Oka.Cauchy.analyticOnNhd_of_differentiableOn ho h3 _ hz'

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
