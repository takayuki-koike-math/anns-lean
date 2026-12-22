module

public import ANNS.ChapterIII.UedaBall
public import ANNS.ChapterIII.PluriharmonicWindows

/-! # ANNS III.2.204. A fixed finite refinement by connected coordinate neighborhoods -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate

open Set Metric
set_option backward.defeqAttrib.useBackward true
open ComplexGeometry Filter
open scoped Topology
variable {X J I : Type} [TopologicalSpace X] {A : Atlas X} {U : J → Opens X}
variable {x y : X} {f : X → ℂ}

def Oscillation (A : Atlas X) (U W : Opens X) : Prop :=
  ∀ f : X → ℂ, (∀ x ∈ U, A.Good f x) → (∀ x ∈ U, ‖f x‖ ≤ 1) →
    ∀ x y, x ∈ W → y ∈ W → ‖f x - f y‖ ≤ 4 * (1 - ‖f y‖)

theorem small_window (A : Atlas X) {D : Opens X} (hx : x ∈ D) :
    ∃ W : Opens X, x ∈ W ∧ W ≤ D ∧ IsConnected (W : Set X) ∧ Oscillation A D W := by
  let a := A.chart x
  have hs : x ∈ a.e.source := A.mem x
  obtain ⟨R,hR,h⟩ := Metric.isOpen_iff.mp (Atlas.open_coords a D.isOpen) _
    (Atlas.mem_coords hs hx)
  have h' : ball (a.e x) (R / 16) ⊆ Atlas.coordsOn a D :=
    (ball_subset_ball (by linarith : R / 16 ≤ R)).trans h
  obtain ⟨hx',ho,hc,hs',_,_⟩ := Atlas.connected_window hs isOpen_ball
    (convex_ball _ _) h' (mem_ball_self (by positivity))
  refine ⟨⟨_,ho⟩,hx',hs',hc,?_⟩
  intro g hg hb
  have hd : DifferentiableOn ℂ (g ∘ a.e.symm) (ball (a.e x) R) :=
    (Atlas.good_coords (A.admits_chart x) hg).differentiableOn.mono h
  rintro _ _ ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
  exact ball_oscillation (f := g ∘ a.e.symm) (x := z) (y := w) hd
    (fun t ht => hb _ (h ht).2) hz hw

structure Refinement (A : Atlas X) (U : J → Opens X) where
  Index : Type
  finite : Fintype Index
  tag : Index → J
  patch : Index → Opens X
  inside : ∀ i, patch i ≤ U (tag i)
  connected : ∀ i, IsConnected (patch i : Set X)
  covers : ∀ x, ∃ i, x ∈ patch i
  bound : ∀ i, Oscillation A (U (tag i)) (patch i)

theorem refinement [CompactSpace X] (A : Atlas X) (U : J → Opens X)
    (hc : ∀ x, ∃ j, x ∈ U j) : Nonempty (Refinement A U) := by
  choose j hj using hc
  choose W hw hsub hconn hosc using fun x => small_window A (hj x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X))
    (fun x => (W x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hw x⟩)
  refine ⟨⟨↥s,inferInstance,fun x => j x,fun x => W x,fun x => hsub x,
    fun x => hconn x,?_,fun x => hosc x⟩⟩
  intro y
  obtain ⟨i,hi,hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  exact ⟨⟨i,hi⟩,hy⟩

end ANNS.ChapterIII.UedaEstimate

