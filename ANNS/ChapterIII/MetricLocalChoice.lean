module

public import ANNS.ChapterIII.MetricCollar

/-! # ANNS III.2.113. The same finite list of local weights works throughout a neighborhood, at every scale. -/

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

def indices (x : X) : Finset (WeightChart L) := (a.locally.point_finite x).toFinset

theorem mem_indices {i : WeightChart L} : i ∈ a.indices x ↔ x ∈ a.U i :=
  (a.locally.point_finite x).mem_toFinset

theorem has_indices (x : X) : (a.indices x).Nonempty := by
  obtain ⟨k,hk⟩ := a.cover x
  exact ⟨k,a.mem_indices.mpr (a.in_upper k hk)⟩

theorem keep_indices (x : X) : ∀ᶠ y in 𝓝 x, a.indices x ⊆ a.indices y := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ a.indices x, y ∈ a.U i :=
    (eventually_all_finite (a.indices x).finite_toSet).mpr
      fun i hi => (a.outer i).eventually_mem (a.mem_indices.mp hi)
  exact h.mono fun _ hy i hi => a.mem_indices.mpr (hy i hi)

theorem cores_near (x : X) : ∀ᶠ y in 𝓝 x, ∀ k, y ∈ a.D k → k ∈ a.indices x := by
  have hf : LocallyFinite (fun i => closure (a.D i)) := a.locally.subset a.buffer
  filter_upwards [hf.eventually_subset (fun _ => isClosed_closure) x] with y hy
  exact fun k hk => a.mem_indices.mpr (a.buffer k (hy (subset_closure hk)))

theorem new_indices (x : X) : ∀ᶠ y in 𝓝 x, ∀ i ∈ a.indices y, i ∉ a.indices x →
    a.B i + 2 ≤ a.penalty i y := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ {i | x ∈ closure (a.U i)}, x ∉ a.U i →
      a.B i + 2 ≤ a.penalty i y := by
    apply (eventually_all_finite (a.locally.closure.point_finite x)).mpr
    intro i _
    by_cases hi : x ∈ a.U i
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    exact (a.penalty_large i hi).mono fun _ hy _ => hy
  filter_upwards [h,a.locally.closure.eventually_subset (fun _ => isClosed_closure) x]
    with y hy hh
  intro i hi hn
  exact hy i (hh (subset_closure (a.mem_indices.mp hi))) (mt a.mem_indices.mpr hn)

def combined (j : ℕ) (x : X) : ℝ :=
  finSoft (a.indices x) j (fun i => a.part i j x)

theorem locally_fixed (x : X) :
    ∀ᶠ y in 𝓝 x, ∀ j, a.combined j y = finSoft (a.indices x) j (fun i => a.part i j y) := by
  filter_upwards [a.keep_indices x,a.cores_near x,a.new_indices x] with y hs hc hn
  intro j
  apply finSoft_delete (a.has_indices x) hs
  intro i hi hni
  obtain ⟨k,hk,h⟩ := a.beaten i (a.mem_indices.mp hi) (hn i hi hni)
  exact ⟨k,hc k hk,h j⟩

theorem combined_anti (hp : s.Semipositive) (x : X) : Antitone (fun j => a.combined j x) :=
  fun _ _ hij => finSoft_decr (a.has_indices x) hij fun i hi =>
    a.part_anti i hp (a.mem_indices.mp hi) hij

theorem part_smooth {i : WeightChart L} (d : L.Display) {z : H d.dim}
    (hz : z ∈ d.domain) (hi : i ∈ a.indices (d.e.symm z)) (j : ℕ) :
    ContDiffAt ℝ ∞ (a.part i j ∘ d.e.symm) z := by
  have hx := (a.in_region i (a.mem_indices.mp hi)).1
  have ht : ContDiffAt ℝ ∞ (i.a.e ∘ d.e.symm) z :=
    ((d.analytic hz (good_chart i.a.admitted (i.a.source hx))).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h₁ := (s.reference.smooth_weight i.a).contDiffAt
    (i.a.domain.isOpen.mem_nhds (i.a.to_domain hx))
  have h₂ : ContDiffAt ℝ ∞ (s.reference.weight i.a ∘ d.e.symm) z := by
    apply (h₁.comp z ht).congr_of_eventuallyEq
    filter_upwards [(d.e.continuousAt_symm hz.1).eventually
      (i.a.e.open_source.eventually_mem (i.a.source hx))] with w hw
    simp only [Function.comp_apply,i.a.e.left_inv hw]
  exact (((i.raw_smooth s j).contDiffAt.comp z ht).sub h₂).sub (a.penalty_smooth i d hz)

theorem combined_smooth (j : ℕ) (d : L.Display) :
    ContDiffOn ℝ ∞ (a.combined j ∘ d.e.symm) d.domain := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  have hg := finSoft_smooth (a.has_indices (d.e.symm z)) j
    (G := fun w i => a.part i j (d.e.symm w)) (fun _ hi => a.part_smooth d hz hi j)
  apply hg.congr_of_eventuallyEq
  filter_upwards [(d.e.continuousAt_symm hz.1).eventually (a.locally_fixed (d.e.symm z))]
    with y hy
  exact hy j

end Assembly

end ANNS.ChapterIII.MetricRegularization
