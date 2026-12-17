module

public import ANNS.ChapterIII.LeafAtlas
public import ANNS.ChapterIII.UnderlyingSmooth

/-! # ANNS III.2.10(iii). The new complex atlas induces the given smooth structure -/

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

namespace LeviLeaf

open Function Complex Hypersurface OneOne Defining

variable {L E : Type} [TopologicalSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas X} {ι : L → X} {u : E} {p q : L}

variable [ChartedSpace E L] [FiniteDimensional ℝ E] {M : Set X}

namespace Integral

variable (h : Integral E A M ι (m+1))

theorem compatible (p : L) :
    ContDiffAt ℝ ∞ ((h.frame p).s ∘ (chartAt E p).symm) (chartAt E p p) ∧
    ContDiffAt ℝ ∞ ((chartAt E p) ∘ (h.frame p).s.symm) ((h.frame p).s p) := by
  obtain ⟨s,he,hd,hr⟩ := (h.charts p).choose_spec.2
  have hs : (h.frame p).s = (chartAt E p).trans s := he
  have hp := h.here p
  rw [hs] at hp ⊢
  let a := chartAt E p
  have ha : p ∈ a.source := hp.1
  have hu : a p ∈ s.source := hp.2
  constructor
  · apply (hd _ hu).congr_of_eventuallyEq
    filter_upwards [a.open_target.eventually_mem (a.map_source ha)] with z hz
    exact congrArg s (a.right_inv hz)
  · apply (hr _ (s.map_source hu)).congr_of_eventuallyEq
    have ht : s.symm (s (a p)) ∈ a.target := by rw [s.left_inv hu]; exact a.map_source ha
    filter_upwards [(s.continuousAt_symm (s.map_source hu)).eventually
      (a.open_target.eventually_mem ht)] with z hz
    exact a.right_inv hz

theorem smooth_structure :
    letI := h.pure_leaf.charted
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H m) ∞ (id : L → L) ∧
      ContMDiff 𝓘(ℝ,H m) 𝓘(ℝ,E) ∞ (id : L → L) := by
  let := h.pure_leaf.charted
  constructor
  · exact fun p ↦ contMDiffAt_iff.mpr ⟨continuousAt_id,(h.compatible p).1.contDiffWithinAt⟩
  · exact fun p ↦ contMDiffAt_iff.mpr ⟨continuousAt_id,(h.compatible p).2.contDiffWithinAt⟩

end Integral

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
