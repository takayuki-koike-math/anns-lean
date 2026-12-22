module

public import ANNSUedaBridge.ZeroLimit

/-! # ANNS IV.1.44. The radial tubes about the zero section give a local basis. -/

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
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

abbrev center (V : X → Type) [∀ x, AddCommGroup (V x)] : Set (Total V) :=
  {z | z.snd = 0}

omit [T2Space X] [SecondCountableTopology X] in
theorem center_le (i : ℕ) : center V ⊆ (domain P (stageDisc i) : Set (Total V)) := by
  intro z hz
  obtain ⟨j,hj⟩ := P.cover z.proj
  refine ⟨j,hj,?_⟩
  change z.snd = 0 at hz
  rw [coord_zero,Presentation.coeff,hz,map_zero]
  exact zero_mem i

omit [T2Space X] [SecondCountableTopology X] in
theorem continuous_insertion (hi : x ∈ P.U i) :
    ContinuousAt (fun y : X × ℂ => Line.insert P u i y.1 y.2) (x,0) := by
  have c : Continuous (fun y : X × ℂ => (y.1,fun _ : Fin 1 => y.2)) :=
    continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)
  exact (parametrization_regular P u (i:=i) (y:=(x,(0:H 1))) hi).1.comp
    (f:=fun y : X × ℂ => (y.1,fun _ : Fin 1 => y.2)) (x:=(x,(0:ℂ))) c.continuousAt

variable (W : Opens (Total V)) (hw : center V ⊆ (W : Set (Total V)))
include h hw

theorem shrink_at (x : X) :
    ∃ V₀ ∈ 𝓝 x,∃ n,∀ z ∈ domain P (stageDisc n),z.proj ∈ V₀ → z ∈ W := by
  obtain ⟨i,hi⟩ := P.cover x
  obtain ⟨a,p⟩ := represents h
  have e : Line.insert P 0 i x 0 ∈ W := by
    apply hw
    change P.write i x (fun _ : Fin 1 => phaseOf ((0 : P.I → Torus) i) * 0) = 0
    simp only [mul_zero]
    exact map_zero _
  obtain ⟨U,hU,D,hD,l⟩ := mem_nhds_prod_iff.mp
    ((continuous_insertion P 0 hi).preimage_mem_nhds (W.isOpen.mem_nhds e))
  obtain ⟨R,hR,q⟩ := Metric.mem_nhds_iff.mp hD
  obtain ⟨n,_,hn⟩ := smaller 0 hR
  refine ⟨U ∩ P.U i,inter_mem hU ((P.U i).isOpen.mem_nhds hi),n,?_⟩
  intro z hz hv
  have a := (p.mem 0 h (radial n) hv.2).mp hz
  have b : coord P 0 i z ∈ D := q (Metric.mem_ball.mpr
    (by rw [dist_zero_right];exact (mem_disc.mp a).1.trans hn))
  have f : Line.insert P 0 i z.proj (coord P 0 i z) ∈ W :=
    l (show (z.proj,coord P 0 i z) ∈ U ×ˢ D from ⟨hv.1,b⟩)
  rwa [insert_coord P 0 hv.2] at f

end LinearTube
end
end ANNS.ChapterIV.JetTopology
