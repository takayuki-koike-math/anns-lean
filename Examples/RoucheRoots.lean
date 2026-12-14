import ANNS.ChapterI.RootMatchingMetric

open ANNS.RootContinuity ANNS.RootContinuity.Rouche Metric
open scoped Topology

example {n : ℕ} (z w : Fin n → ℂ) (a : ℂ) (r : ℝ) (hr : 0 < r)
    (h : ∀ x ∈ sphere a r,‖(rootPolynomial w).eval x-(rootPolynomial z).eval x‖ <
      ‖(rootPolynomial z).eval x‖) :
    Fintype.card {i // dist (z i) a < r}=Fintype.card {i // dist (w i) a < r} := by
  rw [← count_card,← count_card,rouche z w hr h]

example {n : ℕ} {T : Type*} [TopologicalSpace T] (a : T → Fin n → ℂ)
    (ha : ∀ i,Continuous (fun t ↦ a t i)) :
    Continuous (fun t ↦ unorderedRoots (a t)) :=
  lemma_1_3_rouche a ha
