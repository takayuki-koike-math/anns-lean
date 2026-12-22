module

public import ANNSUedaBridge.SurfaceBundleCharts

/-! # ANNS IV.6.14. Regularity of the adapted coordinates in the original ANNS atlas. -/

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

variable {z : Total V}

theorem forward (hz : z ∈ (chart P b x).source) :
    P.total.Good (chart P b x) z := by
  let i := index P x
  let p := P.e i z
  have hp : p.1 ∈ (b.coord x).source := hz.2.1
  have hu : B.Good (b.coord x) p.1 := good_chart (b.admitted x) hp
  have hv : (B.prod (plain 1)).Good Prod.snd p := regular_plain.mp (snd B (plain 1) p)
  have g : (B.prod (plain 1)).Good (productChart b x) p :=
    AnalyticAt.prod (hu.comp (fst B (plain 1) p)) hv
  have h : P.total.Good ((productChart b x) ∘ (P.e i)) z :=
    g.comp ((P.hol i).forward z hz.1)
  exact h.postcomp (axes.analyticAt _)

theorem detects {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : Total V → E}
    (hz : z ∈ (chart P b x).source)
    (hf : AnalyticAt ℂ (f ∘ (chart P b x).symm) (chart P b x z)) : P.total.Good f z := by
  apply ((forward P b hz).postcomp hf).congr
  filter_upwards [(chart P b x).eventually_left_inverse hz] with y hy
  exact congrArg f hy

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
