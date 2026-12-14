module

public import ANNS.ChapterI.TestFunctionLF
public import ANNS.ChapterI.StrictLFBounded

/-! # The bounded-stage theorem for the actual test-function LF topology -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.TestFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Opens E)
variable (K : ANNS.SmoothFunctions.CompactCover (U : Set E))

theorem stages_monotone (hm : Monotone K.sets) : Monotone (fun n ↦ stage U (K.sets n)) := by
  intro i j hij f hf x hx
  exact hf x (fun h ↦ hx (hm hij h))

theorem stages_cover (hK : K.CoversLocally) (hm : Monotone K.sets) (f : Space U) :
    ∃ n, f ∈ stage U (K.sets n) := by
  obtain ⟨n, hn⟩ := K.compact_subset_stage hK hm f.hasCompactSupport f.tsupport_subset
  exact ⟨n, fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hn h))⟩

/-- The original mathlib LF topology satisfies the abstract final-topology property. -/
theorem stages_isFinal (hK : K.CoversLocally) (hm : Monotone K.sets) :
    ANNS.StrictLF.IsFinal (fun n ↦ stage U (K.sets n)) := by
  intro t htadd htsmul htlc hst
  apply (TestFunction.topologicalSpace_le_iff (t := t)).mpr
  rw [TestFunction.originalTop]
  apply iSup₂_le
  intro L hLU
  rw [← continuous_iff_coinduced_le]
  obtain ⟨n, hn⟩ := K.compact_subset_stage hK hm L.isCompact hLU
  let : TopologicalSpace (Space U) := TestFunction.topologicalSpace U ℂ ⊤
  let f : ANNS.SmoothSupported.Space L → stage U (K.sets n) := fun g ↦
    ⟨TestFunction.ofSupportedIn hLU g, fun x hx ↦ g.zero_on_compl (fun h ↦ hx (hn h))⟩
  have hf : @Continuous _ _ ContDiffMapSupportedIn.topologicalSpace
      (induced Subtype.val (TestFunction.topologicalSpace U ℂ ⊤)) f :=
    (TestFunction.continuous_ofSupportedIn hLU).subtype_mk _
  exact @Continuous.comp _ _ _ _ _ t _ _ (hst n) hf

/-- A bounded family of test functions has a common compact support in the chosen exhaustion. -/
theorem bounded_subset_stage (hK : K.CoversLocally) (hm : Monotone K.sets)
    {B : Set (Space U)} (hB : Bornology.IsVonNBounded ℝ B) :
    ∃ n, ∀ f ∈ B, tsupport f ⊆ K.sets n := by
  obtain ⟨n, hn⟩ := ANNS.StrictLF.bounded_subset_stage (fun n ↦ stage U (K.sets n))
    (stages_monotone U K hm) (stages_cover U K hK hm)
    (fun n ↦ stage_closed U (K.sets n)) (stages_isFinal U K hK hm) hB
  refine ⟨n, fun f hf ↦ ?_⟩
  apply closure_minimal _ (K.compact n).isClosed
  intro x hx
  by_contra h
  exact hx (hn hf x h)

/-- Boundedness in the LF topology is exactly boundedness in one fixed-support stage. -/
theorem bounded_iff_stage (hK : K.CoversLocally) (hm : Monotone K.sets)
    (B : Set (Space U)) : Bornology.IsVonNBounded ℝ B ↔
      ∃ n, B ⊆ stage U (K.sets n) ∧
        Bornology.IsVonNBounded ℝ ((stage U (K.sets n)).subtype ⁻¹' B) :=
  ANNS.StrictLF.bounded_iff (fun n ↦ stage U (K.sets n)) (stages_monotone U K hm)
    (stages_cover U K hK hm) (fun n ↦ stage_closed U (K.sets n))
    (stages_isFinal U K hK hm) B

end ANNS.TestFunctions
