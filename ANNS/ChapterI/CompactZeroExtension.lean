module

public import ANNS.ChapterI.CompactFormStokes

/-! # Smooth zero extension of a function supported inside an open set

Only relative support inside the open set is required. The compact carrier
stays away from the edge, so the indicator is locally zero there.
-/

@[expose] public section
noncomputable section
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.LocalCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U K : Set E} {f : E → F}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem indicator_tsupport_subset (hK : IsClosed K)
    (hf : ∀ x ∈ U,x ∉ K → f x=0) : tsupport (U.indicator f) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hn
  apply hx
  by_cases hu : x ∈ U
  · rw [indicator_of_mem hu,hf x hu hn]
  · exact indicator_of_notMem hu f

theorem contDiff_indicator {k : ℕ∞} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hs : ∀ x ∈ U,x ∉ K → f x=0) : ContDiff ℝ k (U.indicator f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · apply (hf.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    exact indicator_of_mem hy f
  · have hn : x ∉ tsupport (U.indicator f) :=
      fun h ↦ hx (hKU (indicator_tsupport_subset hK hs h))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem hasCompactSupport_indicator (hK : IsCompact K)
    (hs : ∀ x ∈ U,x ∉ K → f x=0) : HasCompactSupport (U.indicator f) :=
  hK.of_isClosed_subset (isClosed_tsupport _) (indicator_tsupport_subset hK.isClosed hs)

end ANNS.LocalCalculus
