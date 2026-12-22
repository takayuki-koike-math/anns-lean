module

public import ANNS.ChapterIII.MetricIncreasingApproximation

/-! # ANNS III.2.113. Only zero-penalty charts affect the jet of late approximants at a regular point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2140000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent Filter Set Function Atlas HolBundle HolBundle.Presentation Bundle
open Plurisubharmonic Plurisubharmonic.Representation Plurisubharmonic.Mollifier
open MeasureTheory _root_.Metric
open scoped Topology Manifold ContDiff Classical ComplexOrder ComplexConjugate

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {L : Presentation A V 1}
    {x y : X} {n : ℕ}

namespace Assembly

variable {s : L.SingularMetric} (a : Assembly s)

/-- The list may depend on the center and on the index. The identity holds
on a neighborhood, so its derivatives can be used at the center. -/
structure LocalList (x : X) (j : ℕ) (t : Finset (WeightChart L)) : Prop where
  nonempty : t.Nonempty
  sub : t ⊆ a.indices x
  germ : ∀ᶠ y in 𝓝 x, a.combined j y = finSoft t j (fun i => a.part i j y)

theorem full_list (x : X) (j : ℕ) : a.LocalList x j (a.indices x) :=
  ⟨a.has_indices x,Finset.Subset.refl _,(a.locally_fixed x).mono fun _ h => h j⟩

def free (x : X) := (a.indices x).filter (fun i => a.penalty i x = 0)

theorem mem_free {i : WeightChart L} :
    i ∈ a.free x ↔ i ∈ a.indices x ∧ a.penalty i x = 0 := Finset.mem_filter

theorem free_sub (x : X) : a.free x ⊆ a.indices x := Finset.filter_subset _ _

theorem has_free (x : X) : (a.free x).Nonempty := by
  obtain ⟨k,hk⟩ := a.cover x
  exact ⟨k,a.mem_free.mpr ⟨a.mem_indices.mpr (a.in_upper k hk),a.penalty_zero k hk⟩⟩

theorem free_list (h : a.Regular x) : ∀ᶠ j in atTop, a.LocalList x j (a.free x) := by
  obtain ⟨k,hk⟩ := a.has_free x
  obtain ⟨hk',he⟩ := a.mem_free.mp hk
  have ht : ∀ᶠ j in atTop, ∀ i ∈ a.indices x, i ∉ a.free x →
      a.part i j x + width j < a.part k j x := by
    apply (eventually_all_finite (a.indices x).finite_toSet).mpr
    intro i hi
    by_cases hb : i ∈ a.free x
    · exact Eventually.of_forall fun _ hn => (hn hb).elim
    have hp : 0 < a.penalty i x := lt_of_le_of_ne (a.penalty_nn i _)
      fun e => hb (a.mem_free.mpr ⟨hi,e.symm⟩)
    have hh := ((a.part_limit h hi).add width_zero).eventually_lt (a.part_limit h hk')
      (by rw [he]; linarith)
    exact hh.mono fun _ hh _ => hh
  filter_upwards [ht] with j hj
  refine ⟨a.has_free x,a.free_sub x,?_⟩
  have hl := finSoft_eventually (j := j) (f := fun i => a.part i j) hk (a.free_sub x)
    (fun i hi => a.part_cont i j (a.mem_indices.mp hi)) hj
  filter_upwards [hl,a.locally_fixed x] with y hy hy'
  exact (hy' j).trans hy

theorem local_weight {j : ℕ} {t : Finset (WeightChart L)} (ht : a.LocalList x j t)
    (d : L.Display) (hd : x ∈ d.base) :
    ∀ᶠ y in 𝓝 x, (a.metrics j).weight d y =
      finSoft t j (fun i => a.part i j y + s.reference.weight d y) := by
  filter_upwards [ht.germ,d.base.isOpen.eventually_mem hd] with y hy hy'
  rw [a.weights j d hy',hy]
  exact (finSoft_add ht.nonempty j (fun i => a.part i j y) _).symm

end Assembly

end ANNS.ChapterIII.MetricRegularization
