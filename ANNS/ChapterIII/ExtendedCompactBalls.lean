module

public import ANNS.ChapterIII.ExtendedSubdivision

/-! # ANNS III.2.107. Compact bounded neighborhoods on any complete Riemannian manifold -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ChapterIII.ExtendedCutoff
open Metric Manifold

open scoped Bundle ENNReal NNReal


variable {M : Type*} [EMetricSpace M] [LocallyCompactSpace M] [CompleteSpace M]

theorem balls (h : Split M) (x : M) (r : ℝ) (hr : 0 ≤ r) :
    IsCompact (closedEBall x (ENNReal.ofReal r)) := by
  have hc : IsClosed (eball x ⊤) := isClosed_eball_top
  let := metricSpaceEMetricBall x ⊤
  have : CompleteSpace (eball x ⊤) := hc.completeSpace_coe
  have : LocallyCompactSpace (eball x ⊤) := hc.locallyCompactSpace
  have : ProperSpace (eball x ⊤) := RiemannianCutoff.proper_of_subdivision (component_split h x)
  let x' : eball x ⊤ := ⟨x,mem_eball_self (by simp)⟩
  have he : (closedEBall x (ENNReal.ofReal r)) = Subtype.val '' closedBall x' r := by
    ext y
    constructor
    · intro hy
      have hy' : y ∈ eball x ⊤ := (mem_closedEBall.mp hy).trans_lt ENNReal.ofReal_lt_top
      refine ⟨⟨y,hy'⟩,mem_closedBall.mpr ((ENNReal.ofReal_le_ofReal_iff hr).mp ?_),rfl⟩
      rw [← edist_dist]
      exact hy
    · rintro ⟨y,hy,rfl⟩
      change edist y x' ≤ _
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (mem_closedBall.mp hy)
  rw [he]
  exact (isCompact_closedBall _ _).image continuous_subtypeVal

theorem compact_near (h : Split M) {K : Set M} (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r) :
    ∃ L : Set M, IsCompact L ∧ ∀ x, infEDist x K < ENNReal.ofReal r → x ∈ L := by
  obtain ⟨t,_,ht⟩ := hK.elim_nhds_subcover (fun x ↦ eball x 1)
    (fun _ _ ↦ eball_mem_nhds _ one_pos)
  let D := fun x : M ↦ closedEBall x (ENNReal.ofReal (r+1))
  refine ⟨⋃ x ∈ t, D x,t.finite_toSet.isCompact_biUnion (fun i _ ↦
    balls h i _ (by positivity)),fun y hy ↦ ?_⟩
  obtain ⟨z,hz,he⟩ := infEDist_lt_iff.mp hy
  obtain ⟨x,hx,hzx⟩ := mem_iUnion₂.mp (ht hz)
  refine mem_iUnion₂.mpr ⟨x,hx,mem_closedEBall.mpr ?_⟩
  rw [ENNReal.ofReal_add hr zero_le_one,ENNReal.ofReal_one]
  exact (edist_triangle _ z _).trans (add_le_add he.le (mem_eball.mp hzx).le)

end ANNS.ChapterIII.ExtendedCutoff
