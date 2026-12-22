module

public import ANNS.ChapterIII.WeierstrassFlagOrder
public import ANNS.ChapterIII.WeierstrassCompactModels

/-! # A finite analytic test for the original simplex and all flags over it -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

variable {ι X : Type} [TopologicalSpace X] {T : Triangulation X ι} {s : Finset ι}

def OrderTests (p q : ↥s → ℝ) : Prop :=
  ((∑ i, p i) = 1 ↔ (∑ i, q i) = 1) ∧
    (∀ i, MatchSign (p i) (q i)) ∧ ∀ j i, (p j < p i ↔ q j < q i)

theorem order_tests (s : Finset ι) (p : ↥s → ℝ) : Rule p OrderTests := by
  have h (i : ↥s) : AnalyticAt ℝ (fun y : ↥s → ℝ => y i) p :=
    (ContinuousLinearMap.proj i : (↥s → ℝ) →L[ℝ] ℝ).analyticAt _
  have h₁ : AnalyticAt ℝ (fun y : ↥s → ℝ => (∑ i, y i) - 1) p := by
    apply AnalyticAt.sub _ analyticAt_const
    exact Finset.analyticAt_fun_sum _ (f := fun i (y : ↥s → ℝ) => y i) (fun i _ => h i)
  have h₂ := Rule.all (P := fun i (y z : ↥s → ℝ) => MatchSign (y i) (z i))
    (fun i => Rule.sign (h i))
  have h₃ := Rule.all (P := fun i (y z : ↥s → ℝ) => ∀ j, MatchSign (y j-y i) (z j-z i))
    (fun i => Rule.all (P := fun j (y z : ↥s → ℝ) => MatchSign (y j-y i) (z j-z i))
      (fun j => Rule.sign ((h j).sub (h i))))
  refine ((Rule.sign h₁).and (h₂.and h₃)).imp ?_
  intro y z he
  exact ⟨by simpa only [sub_eq_zero] using he.1.zero,he.2.1,
    fun j i => by simpa only [sub_neg] using (he.2.2 i j).1⟩

theorem OrderTests.pos {p q : ↥s → ℝ} (h : OrderTests p q) (i : ↥s) :
    0 < p i ↔ 0 < q i := by
  rw [← not_le,← not_le,(h.2.1 i).2]

theorem OrderTests.lift {x y : core T s}
    (h : OrderTests (coords T s x.val) (coords T s y.val)) : SameOrder T x.val y.val := by
  constructor
  · intro i
    by_cases hi : i ∈ s
    · exact h.pos ⟨i,hi⟩
    rw [x.property i hi,y.property i hi]
  intro j i
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · exact h.2.2 ⟨j,hj⟩ ⟨i,hi⟩
    rw [x.property j hj,y.property j hj]
    exact h.pos ⟨i,hi⟩
  rw [x.property i hi,y.property i hi]
  by_cases hj : j ∈ s
  · exact (h.2.1 ⟨j,hj⟩).1
  rw [x.property j hj,y.property j hj]

theorem OrderTests.range {x : core T s} {w : ↥s → ℝ}
    (h : OrderTests (coords T s x.val) w) :
    ∃ y : core T s, coords T s y.val = w ∧ Shared T x.val y.val := by
  obtain ⟨y,he⟩ := core_range T s x w (h.1.mp (core_sum T s x)) h.pos
    (fun i => not_lt.mp fun hl => (core_nonneg T s x i).not_gt ((h.2.1 i).1.mpr hl))
  exact ⟨y,he,core_shared x y (by rw [he]; exact h.pos)⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
