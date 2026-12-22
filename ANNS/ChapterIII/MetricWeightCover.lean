module

public import ANNS.ChapterIII.MetricFrameOverlap

/-! # ANNS III.2.113. Locally finite windows with compact closure and a smaller covering family. -/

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

/-- Two nested open families. Only the larger of the two contributes to the maximum. -/
structure Windows (L : Presentation A V 1) where
  U : WeightChart L → Set X
  D : WeightChart L → Set X
  outer : ∀ i, IsOpen (U i)
  inner : ∀ i, IsOpen (D i)
  room : ∀ i, closure (U i) ⊆ i.region
  buffer : ∀ i, closure (D i) ⊆ U i
  cover : ∀ x, ∃ i, x ∈ D i
  locally : LocallyFinite U

theorem windows (L : Presentation A V 1) [T2Space X] [ParacompactSpace X] :
    Nonempty (Windows L) := by
  obtain ⟨f,hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : WeightChart L => i.region) (fun i => i.open_region)
    (fun x _ => mem_iUnion.mpr (WeightChart.cover L x))
  have h (x : X) : ∃ i, x ∈ support (f i) := by
    obtain ⟨i,hi⟩ := f.exists_pos (mem_univ x)
    exact ⟨i,hi.ne'⟩
  obtain ⟨g,hg⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i => support (f i)) (fun i => (f i).continuous.isOpen_support)
    (fun x _ => mem_iUnion.mpr (h x))
  refine ⟨⟨fun i => support (f i),fun i => support (g i),
    fun i => (f i).continuous.isOpen_support,fun i => (g i).continuous.isOpen_support,
    hf,hg,?_,f.locallyFinite⟩⟩
  intro x
  obtain ⟨i,hi⟩ := g.exists_pos (mem_univ x)
  exact ⟨i,hi.ne'⟩

/-- The competing core may depend on the center. Its index is the same for
all terms of the sequence at that center. -/
theorem compact_competitor {ι : Type} {K : Set X} (hk : IsCompact K)
    (f : ℕ → X → ℝ) (g : ι → ℕ → X → ℝ) (U : ι → Set X)
    (h : ∀ x ∈ K, ∃ i : ι, ∃ B : ℝ, ∀ᶠ y in 𝓝 x,
      y ∈ U i ∧ ∀ j, f j y ≤ g i j y + B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∃ i, x ∈ U i ∧ ∀ j, f j x ≤ g i j x + B := by
  refine hk.induction_on (p := fun S => ∃ B : ℝ, 0 ≤ B ∧
    ∀ x ∈ S, ∃ i, x ∈ U i ∧ ∀ j, f j x ≤ g i j x + B) ?_ ?_ ?_ ?_
  · exact ⟨0,le_rfl,fun _ hx => hx.elim⟩
  · rintro S T he ⟨B,hB,hT⟩
    exact ⟨B,hB,fun _ hx => hT _ (he hx)⟩
  · rintro S T ⟨B,hB,hS⟩ ⟨C,-,hT⟩
    refine ⟨max B C,hB.trans (le_max_left _ _),?_⟩
    rintro x (hx|hx)
    · obtain ⟨i,hi,h⟩ := hS x hx
      exact ⟨i,hi,fun j => (h j).trans (add_le_add_right (le_max_left _ _) _)⟩
    obtain ⟨i,hi,h⟩ := hT x hx
    exact ⟨i,hi,fun j => (h j).trans (add_le_add_right (le_max_right _ _) _)⟩
  intro x hx
  obtain ⟨i,B,hB⟩ := h x hx
  obtain ⟨S,hS,h⟩ := hB.exists_mem
  exact ⟨S,mem_nhdsWithin_of_mem_nhds hS,max B 0,le_max_right _ _,
    fun y hy => ⟨i,(h y hy).1,fun j => ((h y hy).2 j).trans
      (add_le_add_right (le_max_left _ _) _)⟩⟩

namespace Windows

variable (w : Windows L) (i : WeightChart L)

theorem in_upper : w.D i ⊆ w.U i := subset_closure.trans (w.buffer i)
theorem in_region : w.U i ⊆ i.region := subset_closure.trans (w.room i)
theorem in_chart : w.D i ⊆ i.region := (w.in_upper i).trans (w.in_region i)
theorem compact : IsCompact (closure (w.U i)) := i.compact_support isClosed_closure (w.room i)

theorem bound (s : L.SingularMetric) (hp : s.Semipositive) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ closure (w.U i), ∃ k, x ∈ w.D k ∧
      ∀ j, i.relative s j x ≤ k.relative s j x + B := by
  apply compact_competitor (w.compact i) _ _ w.D
  intro x hx
  obtain ⟨k,hk⟩ := w.cover x
  obtain ⟨B,hB⟩ := i.relative_compare k s hp (w.room i hx) (w.in_chart k hk)
  exact ⟨k,B,((w.inner k).eventually_mem hk).and hB⟩

end Windows

end ANNS.ChapterIII.MetricRegularization
