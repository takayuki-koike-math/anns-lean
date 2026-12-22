module

public import ANNSUedaBridge.LineBundleDilation
public import ANNSUedaBridge.AxisShift

/-! # ANNS IV.3.4. The canonical fiber axis on a holomorphic line bundle -/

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
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X]

def axis (p : center V) :
    let _ := charted P b
    (dilation P b).Axis p := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let e := chartAt (ℂ × ℂ) p.val
  have hp : p.val ∈ e.source := mem_chart_source _ _
  let f := fun y => (e y).2
  have hf : ContMDiffOn I₂ 𝓘(ℂ) ∞ f e.source :=
    contDiff_snd.contMDiff.comp_contMDiffOn contMDiffOn_chart
  refine ⟨Main.scalarPointGerm e.source e.open_source f hf p.val hp,f,rfl,?_,?_⟩
  · refine Ueda.Oka.generates_of_transverse_derivative _ (reduced P b) _ e.open_source f hf
      (fun y hy => (center_iff P b (x:=p.val.proj) y hy.2).mp hy.1)
      p.val p.property hp e hp contMDiffOn_chart_symm ?_
    let z := e p.val
    have ht : ContinuousAt (fun t : ℂ => (z.1,t)) z.2 :=
      continuousAt_const.prodMk continuousAt_id
    have eq : (fun t => f (e.symm (z.1,t))) =ᶠ[𝓝 z.2] id := by
      filter_upwards [ht.preimage_mem_nhds (e.open_target.mem_nhds (e.map_source hp))] with t ht
      exact congrArg Prod.snd (e.right_inv ht)
    change deriv (fun t => f (e.symm (z.1,t))) z.2 ≠ 0
    rw [eq.deriv_eq,(hasDerivAt_id _).deriv]
    exact one_ne_zero
  · filter_upwards [e.open_source.mem_nhds hp] with y hy
    intro t
    exact congrArg Prod.snd (scale_coord P b (x:=p.val.proj) y hy t)

def split :
    let _ := charted P b
    (dilation P b).Split := by
  let _ := charted P b
  refine ⟨?_,axis P b⟩
  intro t z
  change (⟨z.proj,(0 : ℂ) • t • z.snd⟩ : Total V) = ⟨z.proj,(0 : ℂ) • z.snd⟩
  rw [zero_smul,zero_smul]

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
