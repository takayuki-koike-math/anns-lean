module

public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-! # Compact closed balls from metric completeness and approximate subdivision

The compactness half of Hopf–Rinow needs only local compactness and this metric form of the length property.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.RiemannianCutoff
open Metric Manifold

variable {X : Type*} [MetricSpace X]

def Subdivision (X : Type*) [MetricSpace X] : Prop :=
  ∀ (x y : X) (a b : ℝ),0 ≤ a → 0 < b → dist x y < a+b →
    ∃ z,dist x z ≤ a ∧ dist z y < b

theorem proper_of_subdivision [CompleteSpace X] [LocallyCompactSpace X]
    (h : Subdivision X) : ProperSpace X := by
  constructor
  intro x r
  let S := {s : ℝ | 0 ≤ s ∧ IsCompact (closedBall x s)}
  have hn : S.Nonempty := ⟨0,le_rfl,by rw [closedBall_zero]; exact isCompact_singleton⟩
  by_cases hb : BddAbove S
  · let R := sSup S
    have hc : IsCompact (closedBall x R) := by
      refine isCompact_iff_totallyBounded_isComplete.mpr ⟨Metric.totallyBounded_iff.mpr ?_,
        isClosed_closedBall.isComplete⟩
      intro ε hε
      obtain ⟨s,⟨hs,hcs⟩,he⟩ := exists_lt_of_lt_csSup hn (show R - ε/2 < R from by linarith)
      obtain ⟨t,ht,hcov⟩ := Metric.totallyBounded_iff.mp hcs.totallyBounded (ε/2) (half_pos hε)
      refine ⟨t,ht,?_⟩
      intro y hy
      have hy' : dist x y ≤ R := by rw [dist_comm]; exact mem_closedBall.mp hy
      obtain ⟨z,hz,hzy⟩ := h x y s (ε/2) hs (half_pos hε) (by linarith)
      obtain ⟨w,hw,hzw⟩ := mem_iUnion₂.mp (hcov (mem_closedBall.mpr ((dist_comm z x).le.trans hz)))
      refine mem_iUnion₂.mpr ⟨w,hw,mem_ball.mpr ?_⟩
      have hz' := mem_ball.mp hzw
      linarith [dist_triangle y z w,dist_comm y z]
    obtain ⟨δ,hδ,hcδ⟩ := hc.exists_isCompact_cthickening
    have hR : 0 ≤ R := le_csSup hb (show 0 ∈ S from
      ⟨le_rfl,by rw [closedBall_zero]; exact isCompact_singleton⟩)
    have hin : R+δ/2 ∈ S := by
      refine ⟨by linarith,hcδ.of_isClosed_subset isClosed_closedBall ?_⟩
      intro y hy
      have hy' : dist x y ≤ R+δ/2 := by rw [dist_comm]; exact mem_closedBall.mp hy
      obtain ⟨z,hz,hzy⟩ := h x y R δ hR hδ (by linarith)
      exact mem_cthickening_of_dist_le y z δ _ (mem_closedBall.mpr ((dist_comm z x).le.trans hz))
        ((dist_comm y z).le.trans hzy.le)
    have : R+δ/2 ≤ R := le_csSup hb hin
    linarith
  · obtain ⟨s,⟨_,hc⟩,hs⟩ := not_bddAbove_iff.mp hb r
    exact hc.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hs.le)

end ANNS.RiemannianCutoff
