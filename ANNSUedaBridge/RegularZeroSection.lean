module

public import ANNSUedaBridge.BundleSurfaceAtlas

/-! # ANNS IV.6.14. The zero section is a smooth reduced curve in the adapted surface. -/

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

theorem center_iff (z : Total V) (hz : z ∈ (chart P b x).source) :
    z ∈ center V ↔ (chart P b x z).2 = 0 := by
  let i := index P x
  have hi : z.proj ∈ P.U i := (P.e i).mem_source.mp hz.1
  rw [coords P b z hz]
  change z.snd = 0 ↔ P.read i z.proj z.snd 0 = 0
  constructor
  · intro h
    rw [h,map_zero]
    rfl
  intro h
  have t : P.read i z.proj z.snd = 0 := by
    funext k
    rw [Subsingleton.elim k 0]
    exact h
  exact (P.write_read hi z.snd).symm.trans ((congrArg (P.write i z.proj) t).trans (map_zero _))

theorem smooth :
    let _ := charted P b
    let _ := manifold P b
    Smooth (center V) := by
  let _ := charted P b
  let _ := manifold P b
  dsimp only
  intro z _
  exact ⟨chartAt (ℂ × ℂ) z,mem_chart_source _ _,contMDiffOn_chart,contMDiffOn_chart_symm,
    fun y hy => center_iff P b (x:=z.proj) y hy⟩

theorem reduced [T2Space X] [SecondCountableTopology X] [CompactSpace X] :
    let _ := charted P b
    let _ := manifold P b
    ReducedAnalyticCurve (center V) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  exact (smooth P b).reduced (center_compact P).isClosed

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
