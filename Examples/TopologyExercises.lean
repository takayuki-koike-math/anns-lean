import ANNS.ChapterI.HausdorffCompacts
import ANNS.ChapterI.ShrinkingCovers
import ANNS.ChapterI.MetricCoverExercise
import ANNS.ChapterI.Partitions

open Set Filter Topology TopologicalSpace
open ANNS.ChapterI

-- A Hausdorff limit of connected compact sets remains connected.
example {X : Type*} [MetricSpace X] (K : ℕ → NonemptyCompacts X) (A : NonemptyCompacts X)
    (hK : ∀ n, IsConnected (K n : Set X)) (hlim : Tendsto K atTop (𝓝 A)) :
    IsConnected (A : Set X) := mini_exercise_3_7_iii hlim hK

-- A prescribed overlap can be enforced without removing points of the compact set.
example {X : Type*} [TopologicalSpace X] {Z U V P Q W : Set X} (hW : IsOpen W)
    (hP : closure P ⊆ U) (hQ : closure Q ⊆ V) (htrace : W ∩ Z = (U ∩ V) ∩ Z) :
    (P \ closure ((P ∩ Q) \ W)) ∩ Z = P ∩ Z :=
  (mini_exercise_3_10_iii hW hP hQ htrace).2.1

-- The single open interval cannot be uniformly shrunk into another cover of itself.
example (r : ℝ) (hr : 0 < r) :
    ANNS.MetricCoverExercise.innerShrink (Ioo (0 : ℝ) 1) (Ioo 0 1) r ≠ univ :=
  (exercise_3_counterexample r hr).2.2

-- A genuine partition of unity has a locally finite family of closed supports.
example {X ι : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : (univ : Set X) ⊆ ⋃ i, U i) :
    ∃ f : ι → C(X, ℝ), LocallyFinite (fun i => tsupport (f i)) ∧
      (∀ i, tsupport (f i) ⊆ U i) ∧ ∀ x, ∑ᶠ i, f i x = 1 := by
  obtain ⟨f, _, hfinite, hsupport, hsum⟩ := mini_exercise_3_14_ii U hU hcover
  exact ⟨f, hfinite, hsupport, hsum⟩
