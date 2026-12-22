module

public import ANNS.ChapterIII.FiberLineDomain

/-! # ANNS III.2.205–207. Joint holomorphy of the scalar trivializations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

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

open ComplexGeometry.Atlas

def parametrization (i : P.I) (y : X × H 1) : Total V :=
  insert P u i y.1 (y.2 0)

theorem parametrization_regular {y : X × H 1} (hi : y.1 ∈ P.U i) :
    (B.prod (plain 1)).RegularAt P.total (parametrization P u i) y := by
  refine (P.regular_iff (i := i) hi).mpr ⟨fst B (plain 1) y,?_⟩
  have d : (B.prod (plain 1)).Good Prod.snd y := regular_plain.mp (snd B (plain 1) y)
  have e : (B.prod (plain 1)).Good
      (fun z : X × H 1 => fun _ : Fin 1 => phaseOf (u i) * z.2 0) y :=
    good_pi.mpr fun _ => (good_const _).mul (good_pi.mp d 0)
  apply e.congr
  filter_upwards [continuousAt_fst.eventually ((P.U i).isOpen.eventually_mem hi)] with z hz
  exact (P.read_write hz _).symm

theorem insert_continuous (hi : x ∈ P.U i) (w : ℂ) :
    ContinuousAt (insert P u i x) w := by
  have e : Continuous (fun z : ℂ => (x,fun _ : Fin 1 => z)) :=
    continuous_const.prodMk (continuous_pi fun _ => continuous_id)
  exact (parametrization_regular P u (i := i) (y := (x,fun _ => w)) hi).1.comp
    (f := fun z : ℂ => (x,fun _ : Fin 1 => z)) e.continuousAt

theorem in_window {y : X} {v : H (B.chart y).dim} (t : H 1)
    {g : X × H 1 → ℂ} (hv : v ∈ (B.chart y).e.target)
    (hg : (B.prod (plain 1)).Good g ((B.chart y).e.symm v,t)) :
    AnalyticAt ℂ (fun q : H (B.chart y).dim × H 1 => g ((B.chart y).e.symm q.1,q.2)) (v,t) := by
  let L := Chart.flatten (B.chart y).dim 1
  let a := (B.prod (plain 1)).chart (y,0)
  have hm : ((B.chart y).e.symm v,t) ∈ a.e.source :=
    ⟨(B.chart y).e.map_target hv,mem_univ _⟩
  have k := (good_iff ((B.prod (plain 1)).admits_chart (y,0)) hm).mp hg
  change AnalyticAt ℂ (g ∘ a.e.symm) (L ((B.chart y).e ((B.chart y).e.symm v),t)) at k
  rw [(B.chart y).e.right_inv hv] at k
  apply (k.comp (L.analyticAt _)).congr
  filter_upwards with q
  change g ((B.chart y).e.symm (L.symm (L q)).1,(L.symm (L q)).2) = _
  rw [L.symm_apply_apply]

theorem to_product {W : Opens X} {f : Total V → ℂ} (j : W ≤ P.U i)
    (hf : ∀ x ∈ W, ∀ w ∈ A, P.total.Good f (insert P u i x w)) :
    ProductHol B W A (fun x w => f (insert P u i x w)) := by
  intro y v hv
  let a := (B.chart y).e
  let e := (a.symm v.1,fun _ : Fin 1 => v.2)
  have he : e.1 ∈ P.U i := j hv.1.2
  have k := (hf _ hv.1.2 _ hv.2).comp (F := parametrization P u i) (x := e)
    (parametrization_regular P u (y := e) he)
  have t := in_window (B := B) (y := y) (v := v.1) e.2 hv.1.1 k
  have h : AnalyticAt ℂ (fun q : H (B.chart y).dim × ℂ =>
      (q.1,fun _ : Fin 1 => q.2)) v :=
    analyticAt_fst.prod (analyticAt_pi_iff.mpr fun _ => analyticAt_snd)
  exact t.comp (f := fun q : H (B.chart y).dim × ℂ => (q.1,fun _ : Fin 1 => q.2)) h

end ANNS.ChapterIII.FiberExpansion.Line

