module

public import ANNSUedaBridge.CompactZeroSection
public import ANNSUeda.RegularCurve

/-! # ANNS IV.6.14. The complex surface charts of the total space from arbitrary linear frames. -/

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

def first : H 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
def axes : (H 1 × H 1) ≃L[ℂ] (ℂ × ℂ) := first.prodCongr first

def index (x : X) := (P.cover x).choose

theorem local_base (x : X) : x ∈ P.U (index P x) := (P.cover x).choose_spec

def productChart (x : X) : OpenPartialHomeomorph (X × H 1) (H 1 × H 1) :=
  (b.coord x).prod (OpenPartialHomeomorph.refl (H 1))

def chart (x : X) : OpenPartialHomeomorph (Total V) (ℂ × ℂ) :=
  ((P.e (index P x)).toOpenPartialHomeomorph.trans (productChart b x)).transHomeomorph
    axes.toHomeomorph

theorem mem (z : Total V) : z ∈ (chart P b z.proj).source := by
  let i := index P z.proj
  have h := (P.e i).mem_source.mpr (local_base P z.proj)
  refine ⟨h,?_,trivial⟩
  change (P.e i z).1 ∈ (b.coord z.proj).source
  have hp : (P.e i z).1 = z.proj := (P.e i).proj_toFun _ h
  rw [hp]
  exact b.mem _

@[instance_reducible]
def charted (P : HolBundle.Presentation B V 1) (b : B.Pure 1) : ChartedSpace (ℂ × ℂ) (Total V) where
  atlas := range (chart P b)
  chartAt z := chart P b z.proj
  mem_chart_source := mem P b
  chart_mem_atlas z := mem_range_self z.proj

theorem coords (z : Total V) (hz : z ∈ (chart P b x).source) :
    chart P b x z = ((b.coord x z.proj) 0,P.coeff (index P x) z 0) := by
  let i := index P x
  have hi : z ∈ (P.e i).source := hz.1
  change ((b.coord x (P.e i z).1) 0,(P.e i z).2 0) = _
  have hp : (P.e i z).1 = z.proj := (P.e i).proj_toFun _ hi
  have eq : P.coeff (index P x) z = (P.e i z).2 := P.read_apply ((P.e i).mem_source.mp hi) _
  rw [hp,eq]

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
