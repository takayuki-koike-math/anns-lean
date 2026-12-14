module

public import ANNS.ChapterI.Topology
public import Mathlib.Topology.PartitionOfUnity

/-! # ANNS Mini-Exercise I.3.14

The Appendix, pp. 800–801, reduces separation to normality and constructs a
partition of unity using a shrinking of the cover. Mathlib supplies these
proved constructions. The returned supports are closed supports, `tsupport`,
and are locally finite, so the finitely supported sum has its intended meaning.
-/

@[expose] public section

open Set Topology

namespace ANNS.ChapterI

/-- ANNS Mini-Exercise I.3.14(i), with the range in `[0,1]` recorded explicitly. -/
theorem mini_exercise_3_14_i {X : Type*} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) :
    ∃ f : C(X, ℝ), EqOn f 0 A ∧ EqOn f 1 B ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 :=
  exists_continuous_zero_one_of_isClosed hA hB hAB

/-- ANNS Mini-Exercise I.3.14(ii). In fact, the given open cover need not be
locally finite: the resulting family of closed supports is locally finite. -/
theorem mini_exercise_3_14_ii {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (univ : Set X) ⊆ ⋃ i, U i) :
    ∃ f : ι → C(X, ℝ), (∀ i x, f i x ∈ Icc (0 : ℝ) 1) ∧
      LocallyFinite (fun i => tsupport (f i)) ∧
      (∀ i, tsupport (f i) ⊆ U i) ∧ ∀ x, ∑ᶠ i, f i x = 1 := by
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hcover
  exact ⟨fun i => f i, fun i x => ⟨f.nonneg i x, f.le_one i x⟩,
    f.locallyFinite_tsupport, hf, fun x => f.sum_eq_one (mem_univ x)⟩

end ANNS.ChapterI
