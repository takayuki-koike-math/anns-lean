module

public import ANNSUedaBridge.SurfaceBundleCharts

/-! # ANNS IV.6.14. Holomorphic functions in the adapted charts on the total space. -/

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

variable {z : Total V} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem in_product {p : X × H 1} {g : X × H 1 → E}
    (hp : p.1 ∈ (b.coord x).source) (hg : (B.prod (plain 1)).Good g p) :
    AnalyticAt ℂ (g ∘ (productChart b x).symm) (productChart b x p) := by
  let a : Chart X := ⟨1,b.coord x⟩
  let c := a.prod ((plain 1).chart 0)
  have h : (B.prod (plain 1)).Admits c := by
    change (B.prod (plain 1)).Admits
      (Chart.prod (⟨1,b.coord x⟩ : Chart X) ((plain 1).chart 0))
    rw [b.recenter]
    exact (B.prod (plain 1)).admits_chart (x,0)
  let f := Chart.flatten 1 1
  have hm : p ∈ c.e.source := ⟨hp,trivial⟩
  have k : AnalyticAt ℂ (g ∘ c.e.symm) (f (productChart b x p)) := (good_iff h hm).mp hg
  apply (k.comp (f.analyticAt _)).congr
  filter_upwards with q
  change g ((productChart b x).symm (f.symm (f q))) = _
  rw [f.symm_apply_apply]
  rfl

theorem inverse {f : Total V → E} (hz : z ∈ (chart P b x).source)
    (hf : P.total.Good f z) : AnalyticAt ℂ (f ∘ (chart P b x).symm) (chart P b x z) := by
  let t := (P.e (index P x)).toOpenPartialHomeomorph
  have hj : z ∈ t.source := hz.1
  have q : (B.prod (plain 1)).Good (f ∘ t.symm) (t z) :=
    (show P.total.Good f (t.symm (t z)) from by rw [t.left_inv hj]; exact hf).comp
      ((P.hol (index P x)).inverse _ (t.map_source hj))
  let y := productChart b x (t z)
  have r : AnalyticAt ℂ ((f ∘ t.symm) ∘ (productChart b x).symm) (axes.symm (axes y)) := by
    rw [axes.symm_apply_apply]
    exact in_product b (x:=x) (p:=t z) hz.2.1 q
  exact r.comp (axes.symm.analyticAt _)

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
