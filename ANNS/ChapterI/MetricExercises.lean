module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.DiscreteUniformity

/-! # ANNS Mini-Exercises I.3.5 and I.3.6

The Appendix (pp. 791–792) gives the infinite discrete 0/1 metric as a bounded
space which is not totally bounded. We use that same example also for part (ii):
it is complete, and its entire underlying set is closed, bounded, and noncompact.
This avoids duplicating the Appendix's alternative infinite-dimensional Hilbert-space example.
-/

@[expose] public section

open Set Metric Bornology

namespace ANNS.MetricExamples

/-- Naturals equipped below with the 0/1 discrete metric, rather than their usual distance. -/
def BoundedDiscreteNat := ℕ

instance : DecidableEq BoundedDiscreteNat := inferInstanceAs (DecidableEq ℕ)
instance : Infinite BoundedDiscreteNat := inferInstanceAs (Infinite ℕ)
instance : Inhabited BoundedDiscreteNat := ⟨(0 : ℕ)⟩

instance : MetricSpace BoundedDiscreteNat where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by simp [eq_comm]
  dist_triangle x y z := by
    by_cases hxy : x = y
    · subst y; simp
    by_cases hyz : y = z
    · subst z; simp
    simp [hxy, hyz]
    split_ifs <;> norm_num
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hne
    simp [hne] at h

@[simp] theorem boundedDiscreteNat_dist (x y : BoundedDiscreteNat) :
    dist x y = if x = y then 0 else 1 := rfl

instance : DiscreteUniformity BoundedDiscreteNat where
  eq_bot := Metric.uniformSpace_eq_bot.mpr ⟨1, zero_lt_one, fun x y h => by simp [h]⟩

theorem boundedDiscreteNat_complete : CompleteSpace BoundedDiscreteNat := inferInstance

theorem boundedDiscreteNat_bounded : IsBounded (univ : Set BoundedDiscreteNat) := by
  apply Metric.isBounded_iff.mpr
  refine ⟨1, fun x _ y _ => ?_⟩
  simp only [boundedDiscreteNat_dist]
  split_ifs <;> norm_num

theorem boundedDiscreteNat_not_compact : ¬ IsCompact (univ : Set BoundedDiscreteNat) := by
  intro h
  exact Set.infinite_univ (h.finite_of_discrete)

theorem boundedDiscreteNat_not_totallyBounded : ¬ TotallyBounded (univ : Set BoundedDiscreteNat) := by
  intro h
  exact boundedDiscreteNat_not_compact
    (isCompact_iff_totallyBounded_isComplete.mpr ⟨h, isClosed_univ.isComplete⟩)

/-- The missing Heine–Borel hypothesis is properness: closed bounded balls need not be compact. -/
theorem boundedDiscreteNat_not_proper : ¬ ProperSpace BoundedDiscreteNat := by
  intro h
  have := h
  exact boundedDiscreteNat_not_compact
    (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_univ, boundedDiscreteNat_bounded⟩)

end ANNS.MetricExamples

namespace ANNS.ChapterI

/-- ANNS Mini-Exercise I.3.5(i), the implication between the standard metric notions. -/
theorem mini_exercise_3_5_i {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (hs : TotallyBounded s) : IsBounded s := hs.isBounded

/-- ANNS Mini-Exercise I.3.5(i)–(ii), an explicit counterexample with all properties checked. -/
theorem mini_exercise_3_5_counterexample :
    CompleteSpace MetricExamples.BoundedDiscreteNat ∧
    IsClosed (univ : Set MetricExamples.BoundedDiscreteNat) ∧
    IsBounded (univ : Set MetricExamples.BoundedDiscreteNat) ∧
    ¬ TotallyBounded (univ : Set MetricExamples.BoundedDiscreteNat) ∧
    ¬ IsCompact (univ : Set MetricExamples.BoundedDiscreteNat) :=
  ⟨MetricExamples.boundedDiscreteNat_complete, isClosed_univ,
    MetricExamples.boundedDiscreteNat_bounded, MetricExamples.boundedDiscreteNat_not_totallyBounded,
    MetricExamples.boundedDiscreteNat_not_compact⟩

/-- ANNS Mini-Exercise I.3.5(iii), the finite-dimensional Euclidean Heine–Borel comparison. -/
theorem mini_exercise_3_5_iii {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompact s ↔ IsClosed s ∧ IsBounded s := isCompact_iff_isClosed_bounded

/-- ANNS Mini-Exercise I.3.6(i), also for subsets. -/
theorem mini_exercise_3_6_i {X : Type*} [MetricSpace X] {s : Set X}
    (hs : IsCompact s) : IsSeqCompact s := hs.isSeqCompact

/-- ANNS Mini-Exercise I.3.6(ii), also for subsets. -/
theorem mini_exercise_3_6_ii {X : Type*} [MetricSpace X] {s : Set X}
    (hs : IsSeqCompact s) : TotallyBounded s := hs.totallyBounded

/-- ANNS Mini-Exercise I.3.6(iii). -/
theorem mini_exercise_3_6_iii (X : Type*) [MetricSpace X] :
    CompactSpace X ↔ SeqCompactSpace X := compactSpace_iff_seqCompactSpace

end ANNS.ChapterI
