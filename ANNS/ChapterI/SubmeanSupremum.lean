module

public import ANNS.ChapterI.SubmeanBoundary

/-! # I.9.7(ii) · suprema of functions indexed by positive integers
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

/-- Reindexing preserves the filter used for the pointwise limit superior. -/
def positiveIndex : ℕ ≃o ℕ+ where
  toFun := Nat.succPNat
  invFun k := k.val - 1
  left_inv n := by change n + 1 - 1 = n; omega
  right_inv k := by
    apply Subtype.ext
    change k.val - 1 + 1 = k.val
    exact Nat.sub_add_cancel k.property
  map_rel_iff' := by
    intro n m
    change n+1 ≤ m+1 ↔ n ≤ m
    omega

theorem SubharmonicOn.bdd_disk (hu : SubharmonicOn u (ball 0 r)) (hr : R < r) :
    BddAbove (u '' ball 0 R) :=
  ((hu.upper.mono (closedBall_subset_ball hr)).bddAbove_of_isCompact
    (isCompact_closedBall _ _)).mono (image_mono ball_subset_closedBall)

/-- The two suprema and the positive indices of ANNS, p.203. -/
theorem mini_exercise_9_7_sup {f : ℕ+ → ℂ → WithBot ℝ} {A α ρ : ℝ}
    (hu : ∀ k,SubharmonicOn (f k) (ball 0 r)) (h0 : 0 < ρ) (hρ : ρ < R) (hr : R < r)
    (hb : BddAbove (range fun k ↦ sSup (f k '' ball 0 R)))
    (hl : ∀ z ∈ ball (0 : ℂ) r,limsup (fun k ↦ f k z) atTop ≤ A) (ha : A < α) :
    ∃ N : ℕ+,∀ k > N,sSup (f k '' ball 0 ρ) ≤ (α : WithBot ℝ) := by
  obtain ⟨B,hB⟩ := hb
  have hb' (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      f (positiveIndex n) z ≤ (↑(B.unbotD 0) : WithBot ℝ) := by
    apply (le_csSup ((hu _).bdd_disk hr) (mem_image_of_mem _ hz)).trans
    apply (show sSup (f (positiveIndex n) '' ball 0 R) ≤ B from hB ⟨_,rfl⟩).trans
    cases B <;> simp
  have hl' (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
      limsup (fun n ↦ f (positiveIndex n) z) atTop ≤ A := by
    rw [show (fun n ↦ f (positiveIndex n) z) = (fun k ↦ f k z) ∘ positiveIndex from rfl,
      limsup_comp,positiveIndex.map_atTop]
    exact hl z hz
  obtain ⟨n,_,hn⟩ := mini_exercise_9_7_ii (fun n ↦ hu (positiveIndex n)) hρ hr hb' hl' ha
  refine ⟨positiveIndex n,fun k hk ↦ ?_⟩
  obtain ⟨m,rfl⟩ := positiveIndex.surjective k
  refine csSup_le ⟨_,mem_image_of_mem _ (mem_ball_self h0)⟩ ?_
  rintro _ ⟨z,hz,rfl⟩
  exact hn m (positiveIndex.lt_iff_lt.mp hk) z (ball_subset_closedBall hz)

end ANNS.OneVariable
