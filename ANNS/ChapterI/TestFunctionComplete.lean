module

public import ANNS.ChapterI.TestFunctionBounded
public import ANNS.ChapterI.StrictLFComplete

/-! # Completeness of the actual test-function LF space, ANNS I.6.44

The completeness theorem concerns mathlib's original topology and uniformity.
The final-topology property and the complete embedded compact-support stages
are theorems, not external inputs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.TestFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Opens E)

theorem range_inclusion {K : Compacts E} (hKU : (K : Set E) ⊆ U) :
    Set.range (inclusion U hKU) = (stage U K : Set (Space U)) := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩ x hx
    exact g.zero_on_compl hx
  · intro hf
    exact ⟨⟨f, f.contDiff, hf⟩, TestFunction.ext (fun _ ↦ rfl)⟩

/-- Each fixed-support subspace is complete with the uniformity inherited from the LF space. -/
theorem stage_isComplete {K : Compacts E} (hKU : (K : Set E) ⊆ U) :
    IsComplete (stage U K : Set (Space U)) := by
  let : CompleteSpace (ANNS.SmoothSupported.Space K) := ANNS.SmoothSupported.completeSpace K
  rw [← range_inclusion U hKU]
  exact (inclusion_isUniformEmbedding U hKU).isComplete_range

/-- The space of test functions is complete; a local compact exhaustion suffices. -/
theorem completeSpace (K : ANNS.SmoothFunctions.CompactCover (U : Set E))
    (hK : K.CoversLocally) (hm : Monotone K.sets) : CompleteSpace (Space U) :=
  ANNS.StrictLF.completeSpace (fun n ↦ stage U (K.sets n)) (stages_monotone U K hm)
    (stages_cover U K hK hm) (stages_isFinal U K hK hm)
    (fun n ↦ stage_isComplete U (K := compactStage U K n) (K.subset n))

/-- A nonempty test-function LF space in positive dimension is not first-countable. -/
theorem not_firstCountable [FiniteDimensional ℝ E] [Nontrivial E]
    (hUn : (U : Set E).Nonempty) (K : ANNS.SmoothFunctions.CompactCover (U : Set E))
    (hK : K.CoversLocally) (hm : Monotone K.sets) : ¬ FirstCountableTopology (Space U) := by
  intro h
  exact not_complete_firstCountable U hUn K hK hm ⟨completeSpace U K hK hm, h⟩

/-- In particular, no metric induces the actual LF topology. -/
theorem not_metrizable [FiniteDimensional ℝ E] [Nontrivial E]
    (hUn : (U : Set E).Nonempty) (K : ANNS.SmoothFunctions.CompactCover (U : Set E))
    (hK : K.CoversLocally) (hm : Monotone K.sets) : ¬ MetrizableSpace (Space U) := by
  intro h
  let := h
  exact not_firstCountable U hUn K hK hm inferInstance

end ANNS.TestFunctions
