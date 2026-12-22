module

public import ANNSUedaBridge.RegularZeroSection

/-! # ANNS IV.6.14. The exact scalar action on each adapted chart, including zero. -/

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

def scale {X : TopCat.{0}} {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    (t : ℂ) (z : Total V) : Total V := ⟨z.proj,t • z.snd⟩

theorem scale_mem (z : Total V) (hz : z ∈ (chart P b x).source) (t : ℂ) :
    scale t z ∈ (chart P b x).source := by
  let i := index P x
  have hi : z ∈ (P.e i).source := hz.1
  have h : z.proj ∈ P.U i := (P.e i).mem_source.mp hi
  have hs : scale t z ∈ (P.e i).source := (P.e i).mem_source.mpr h
  have hp : (P.e i z).1 = z.proj := (P.e i).proj_toFun _ hi
  have hq : (P.e i (scale t z)).1 = z.proj := (P.e i).proj_toFun _ hs
  have hu : (P.e i z).1 ∈ (b.coord x).source := hz.2.1
  refine ⟨hs,?_,trivial⟩
  change (P.e i (scale t z)).1 ∈ (b.coord x).source
  rwa [hq,← hp]

theorem scale_coord (z : Total V) (hz : z ∈ (chart P b x).source) (t : ℂ) :
    chart P b x (scale t z) = ((chart P b x z).1,t * (chart P b x z).2) := by
  rw [coords P b _ (scale_mem P b z hz t),coords P b z hz]
  exact Prod.ext rfl (congrFun (map_smul (P.read (index P x) z.proj) t z.snd) 0)

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
