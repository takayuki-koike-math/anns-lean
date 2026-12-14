module

public import ANNS.ChapterI.Semicontinuity
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Chapter-end Exercise I.3

The proof follows Appendix p. 866: choose a Lebesgue number, estimate distance
to the complement, and use the single open interval `(0,1)` as the counterexample
when compactness is dropped. Empty complements use the convention in ANNS.
-/

@[expose] public section

open Set Metric

namespace ANNS.MetricCoverExercise

variable {X : Type*} [MetricSpace X]

/-- `U^(r)` as an open subset of `Y`; `U = X` is handled as in ANNS. -/
def innerShrink (Y U : Set X) (r : ℝ) : Set Y :=
  {y | U = univ ∨ r < infDist (y : X) Uᶜ}

theorem isOpen_innerShrink (Y U : Set X) (r : ℝ) : IsOpen (innerShrink Y U r) := by
  by_cases hU : U = univ
  · simp [innerShrink, hU]
  · simp only [innerShrink, hU, false_or]
    have hc : Continuous (fun y : Y => infDist (y : X) Uᶜ) :=
      (continuous_infDist_pt Uᶜ).comp continuous_subtypeVal
    exact isOpen_lt continuous_const hc

theorem innerShrink_cover {ι : Type*} {Y : Set X} (hY : IsCompact Y)
    (U : ι → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : Y ⊆ ⋃ j, U j) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ → (⋃ j, innerShrink Y (U j) r) = univ := by
  obtain ⟨r₀, hr₀, hc⟩ := lebesgue_number_lemma_of_metric hY hU hcover
  refine ⟨r₀, hr₀, fun r _ hr => ?_⟩
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨j, hj⟩ := hc y.val y.property
  refine mem_iUnion.mpr ⟨j, ?_⟩
  by_cases hwhole : U j = univ
  · exact Or.inl hwhole
  · right
    have hne : (U j)ᶜ.Nonempty := Set.nonempty_compl.mpr hwhole
    apply hr.trans_le ((le_infDist hne).mpr ?_)
    intro z hz
    by_contra! hd
    exact hz (hj (by simpa only [mem_ball, dist_comm] using hd))

/-- The Appendix's one-member cover fails for every positive shrinking radius. -/
theorem interval_counterexample (r : ℝ) (hr : 0 < r) :
    innerShrink (Ioo (0 : ℝ) 1) (Ioo 0 1) r ≠ univ := by
  let x : ℝ := min (r / 2) (1 / 2)
  have hxpos : 0 < x := lt_min (by linarith) (by norm_num)
  have hxone : x < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hxr : x ≤ r := (min_le_left _ _).trans (by linarith)
  have hdist : infDist x (Ioo (0 : ℝ) 1)ᶜ ≤ r := by
    have h := infDist_le_dist_of_mem (x := x)
      (show (0 : ℝ) ∈ (Ioo (0 : ℝ) 1)ᶜ by simp)
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hxpos] using h.trans
      (show dist x 0 ≤ r by simpa only [Real.dist_eq, sub_zero, abs_of_pos hxpos] using hxr)
  intro heq
  have hx : (⟨x, hxpos, hxone⟩ : Ioo (0 : ℝ) 1) ∈
      innerShrink (Ioo (0 : ℝ) 1) (Ioo 0 1) r := heq.symm ▸ mem_univ _
  rcases hx with hwhole | hlt
  · have hz : (0 : ℝ) ∈ Ioo (0 : ℝ) 1 := hwhole.symm ▸ mem_univ _
    exact (lt_irrefl 0) hz.1
  · exact not_lt_of_ge hdist hlt

theorem interval_not_compact : ¬ IsCompact (Ioo (0 : ℝ) 1) := by
  intro h
  obtain ⟨r₀, hr₀, hc⟩ := innerShrink_cover h (fun _ : Unit => Ioo (0 : ℝ) 1)
    (fun _ => isOpen_Ioo) (fun _ hx => mem_iUnion.mpr ⟨(), hx⟩)
  have heq := hc (r₀ / 2) (by linarith) (by linarith)
  exact interval_counterexample (r₀ / 2) (by linarith) (by simpa only [iUnion_const] using heq)

end ANNS.MetricCoverExercise

namespace ANNS.ChapterI

/-- ANNS chapter-end Exercise I.3: all sufficiently small shrinkings are open covers. -/
theorem exercise_3 {X ι : Type*} [MetricSpace X] {Y : Set X} (hY : IsCompact Y)
    (U : ι → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : Y ⊆ ⋃ j, U j) :
    (∀ r j, IsOpen (MetricCoverExercise.innerShrink Y (U j) r)) ∧
      ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ →
        (⋃ j, MetricCoverExercise.innerShrink Y (U j) r) = univ :=
  ⟨fun r j => MetricCoverExercise.isOpen_innerShrink Y (U j) r,
    MetricCoverExercise.innerShrink_cover hY U hU hcover⟩

/-- ANNS chapter-end Exercise I.3, failure after removing compactness. -/
theorem exercise_3_counterexample (r : ℝ) (hr : 0 < r) :
    IsOpen (Ioo (0 : ℝ) 1) ∧
    ¬ IsCompact (Ioo (0 : ℝ) 1) ∧
    MetricCoverExercise.innerShrink (Ioo (0 : ℝ) 1) (Ioo 0 1) r ≠ univ :=
  ⟨isOpen_Ioo, MetricCoverExercise.interval_not_compact, MetricCoverExercise.interval_counterexample r hr⟩

end ANNS.ChapterI
