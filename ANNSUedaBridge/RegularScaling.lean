module

public import ANNSUedaBridge.FiberScaling
public import ANNSUedaBridge.FiberDilation

/-! # ANNS IV.6.14. Joint holomorphicity of the scalar action on an arbitrary line bundle. -/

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

local notation "J" => ModelWithCorners.prod 𝓘(ℂ) I₂

theorem regular_scale :
    let _ := charted P b
    let _ := manifold P b
    ContMDiff J I₂ ∞ (uncurry (scale (V:=V))) := by
  let _ := charted P b
  let _ := manifold P b
  dsimp only
  intro p
  let c := chartAt (ℂ × ℂ) p.2
  have hz : p.2 ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffOn I₂ I₂ ∞ c c.source := contMDiffOn_chart
  have h : ContMDiffAt J I₂ ∞ (c ∘ Prod.snd) p :=
    (hc.contMDiffAt (c.open_source.mem_nhds hz)).comp p contMDiffAt_snd
  let g : ℂ × Total V → ℂ × ℂ := fun y => ((c y.2).1,y.1 * (c y.2).2)
  have h₁ : ContMDiffAt J 𝓘(ℂ) ∞ (fun y : ℂ × Total V => (c y.2).1) p :=
    contDiff_fst.contMDiff.contMDiffAt.comp p h
  have h₂ : ContMDiffAt J 𝓘(ℂ) ∞ (fun y : ℂ × Total V => (c y.2).2) p :=
    contDiff_snd.contMDiff.contMDiffAt.comp p h
  have hv : ContMDiffAt J 𝓘(ℂ) ∞ Prod.fst p := contMDiffAt_fst
  have hg : ContMDiffAt J I₂ ∞ g p := h₁.prodMk_space (hv.mul h₂)
  have eq (y : ℂ × Total V) (hy : y.2 ∈ c.source) : g y = c (scale y.1 y.2) :=
    (scale_coord P b (x:=p.2.proj) y.2 hy y.1).symm
  have s (y : ℂ × Total V) (hy : y.2 ∈ c.source) : scale y.1 y.2 ∈ c.source :=
    scale_mem P b (x:=p.2.proj) y.2 hy y.1
  have ht : g p ∈ c.target := by rw [eq p hz]; exact c.map_source (s p hz)
  have hi : ContMDiffOn I₂ I₂ ∞ c.symm c.target := contMDiffOn_chart_symm
  apply ((hi.contMDiffAt (c.open_target.mem_nhds ht)).comp p hg).congr_of_eventuallyEq
  filter_upwards [(continuous_snd.continuousAt (x:=p)).preimage_mem_nhds
    (c.open_source.mem_nhds hz)] with y hy
  change scale y.1 y.2 = c.symm (g y)
  rw [eq y hy,c.left_inv (s y hy)]

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
