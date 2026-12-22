module

public import ANNS.ChapterIII.PerezFactorSingle

/-! # ANNS v1.2, III.3.27. Simultaneous factorization at finitely many prescribed zeros -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

open scoped ENat

variable {K : Set ℂ} {F : ℂ → ℂ}

/-- Keep track of all exceptional points, including the value at each
removed zero. The equality holds on the eventual contour as well. -/
theorem remove_product (s : Finset ℂ) (m : ℂ → ℕ) (ha : AnalyticOnNhd ℂ F K)
    (hs : ∀ x ∈ s, x ∈ K) (ho : ∀ x ∈ s, analyticOrderAt F x = m x) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g K ∧
      (∀ x ∈ s, g x ≠ 0) ∧ ∀ z, F z = (∏ x ∈ s, (z-x)^m x) * g z := by
  induction s using Finset.induction_on generalizing F with
  | empty => exact ⟨F,ha,by simp,by simp⟩
  | @insert x s hx ih =>
    have hb := Finset.mem_insert_self x s
    have hin (y) (hy : y ∈ s) : y ∈ insert x s := Finset.mem_insert_of_mem hy
    obtain ⟨f,ef,hx',ax,hf⟩ := remove_zero (ha x (hs x hb)) (ho x hb)
    have af : AnalyticOnNhd ℂ f K := by
      intro y hy
      by_cases e : y = x
      · rwa [e]
      exact (hf y e (ha y hy)).1
    have ord (y) (hy : y ∈ s) : analyticOrderAt f y = m y := by
      have ne : y ≠ x := by rintro rfl;exact hx hy
      exact (hf y ne (ha y (hs y (hin y hy)))).2.trans (ho y (hin y hy))
    obtain ⟨g,ag,hg,eg⟩ := ih af (fun y hy ↦ hs y (hin y hy)) ord
    refine ⟨g,ag,?_,fun z ↦ ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · intro h
        apply hx'
        rw [eg,h,mul_zero]
      exact hg y hy
    rw [ef,eg,Finset.prod_insert hx,mul_assoc]

end ANNS.ChapterIII.Dynamics.Perez.Periodic
