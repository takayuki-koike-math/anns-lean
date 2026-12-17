module

public import ANNS.ChapterIII.ComplexPatch

/-! # ANNS III.2.1. The structure sheaf forces the transition maps to be biholomorphic -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open LocRingSpC Atlas

variable {R S : LocRingSpC} {x y : R.space}

theorem Atlas.represents {A : Atlas X} {W : Opens X} {u : X → ℂ} :
    LocRingSpC.Represents (X := A.object) W u ↔ ∀ x ∈ W, A.Good u x := by
  constructor
  · rintro ⟨t,ht⟩ _ hx
    exact section_good (A := A) t (fun z ↦ (Atlas.value _ z).symm.trans (ht z)) hx
  · exact fun h ↦ ⟨ofGood A W u h,fun z ↦ Atlas.value _ z⟩

namespace Patch

variable (a : Patch R x) (b : Patch R y) {z : R.space}

theorem test {U : Opens R.space} {u : R.space → ℂ}
    (h : LocRingSpC.Represents (X := R) U u) (hz : z ∈ U) (ha : z ∈ a.toChart.e.source) :
    InChart a.toChart u z := by
  rw [a.source] at ha
  obtain ⟨v,rfl⟩ := ha
  have ht := (Atlas.represents (A := domain a.V)).mp (represents_pull h a.i) v hz
  unfold InChart
  rw [a.chart_i]
  exact (domain_iff (u := u ∘ a.toChart.e.symm)
    (fun w ↦ congrArg u (a.symm_chart w).symm)).mp ht

theorem coordinate (j : Fin a.dim) :
    LocRingSpC.Represents (X := R) (imageOpen a.i ⊤) (fun z ↦ a.toChart.e z j) := by
  apply represents_image a.i
  apply (Atlas.represents (A := domain a.V)).mpr
  intro v _
  apply ((good_pi.mp (domain_val a.V v)) j).congr
  exact Eventually.of_forall fun w ↦ congrFun (a.chart_i w).symm j

theorem transition (ha : z ∈ a.toChart.e.source) (hb : z ∈ b.toChart.e.source) :
    Chart.RegularAt a.toChart b.toChart id z := by
  refine ⟨continuousAt_id,?_⟩
  exact (analyticAt_pi_iff (f := fun j w ↦ b.toChart.e (a.toChart.e.symm w) j)).mpr
    fun j ↦ a.test (b.coordinate j) (b.all hb) ha

end Patch

def induced (a : ∀ p : R.space, Patch R p) : Atlas R.space where
  chart p := (a p).toChart
  mem p := (a p).center_mem
  transition p q _ := (a p).transition (a q)

theorem induced_admits (a : ∀ p : R.space, Patch R p) (b : Patch R y) :
    (induced a).Admits b.toChart :=
  fun z hz ↦ ⟨(a z).transition b (a z).center_mem hz, b.transition (a z) hz (a z).center_mem⟩

theorem induced_equivalent (a b : ∀ p : R.space, Patch R p) :
    (induced a).Equivalent (induced b) :=
  ⟨fun x ↦ (a x).transition (b x) (a x).center_mem (b x).center_mem,
   fun x ↦ (b x).transition (a x) (b x).center_mem (a x).center_mem⟩

end ANNS.ChapterIII.ComplexGeometry
