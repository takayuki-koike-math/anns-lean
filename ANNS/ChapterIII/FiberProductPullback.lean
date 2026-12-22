module

public import ANNS.ChapterIII.FiberProductSeries

/-! # ANNS III.2.206–209. Holomorphic evaluation in a varying base and fiber -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2210000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}

theorem ProductHol.pullback {Y : Type} [TopologicalSpace Y] {L : Atlas Y}
    {p : Y → X} {q : Y → ℂ} {y : Y} (h : ProductHol B W A F)
    (hp : L.RegularAt B p y) (hq : L.Good q y) (hy : p y ∈ W) (hw : q y ∈ A) :
    L.Good (fun z => F (p z) (q z)) y := by
  let a := L.chart y
  let b := B.chart (p y)
  let f := fun z => (b.e (p (a.e.symm z)),q (a.e.symm z))
  have d : AnalyticAt ℂ f (a.e y) := hp.2.prod hq
  have e : f (a.e y) ∈ window B W (p y) ×ˢ (A : Set ℂ) := by
    unfold f
    rw [a.e.left_inv (L.mem y)]
    exact ⟨window_mem B hy,hw⟩
  apply ((h (p y) _ e).comp (f := f) d).congr
  have c : ContinuousAt (p ∘ a.e.symm) (a.e y) := by
    apply ContinuousAt.comp _ (a.e.symm.continuousAt (a.e.map_source (L.mem _)))
    rw [a.e.left_inv (L.mem y)]
    exact hp.1
  have m : (p ∘ a.e.symm) (a.e y) ∈ b.e.source := by
    rw [Function.comp_apply,a.e.left_inv (L.mem y)]
    exact B.mem _
  filter_upwards [c.eventually (b.e.eventually_left_inverse m)] with z hz
  exact congrArg (fun x => F x (q (a.e.symm z))) hz

end ANNS.ChapterIII.FiberExpansion

