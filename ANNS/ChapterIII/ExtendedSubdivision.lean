module

public import ANNS.ChapterI.RiemannianCompactBalls

/-! # ANNS III.2.107. Subdividing the Riemannian length distance component by component -/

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


def Split (M : Type*) [EMetricSpace M] : Prop :=
  ∀ x y : M, ∀ a b : ℝ, 0 ≤ a → 0 < b → edist x y < ENNReal.ofReal (a+b) →
    ∃ z, edist x z ≤ ENNReal.ofReal a ∧ edist z y < ENNReal.ofReal b

variable {M : Type*} [EMetricSpace M]

theorem riemannian_split (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [ChartedSpace G M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
    [IsRiemannianManifold 𝓘(ℝ,G) M] : Split M := by
  intro x y a b ha hb hxy
  by_cases h : edist x y ≤ ENNReal.ofReal a
  · exact ⟨y,h,by rw [edist_self]; exact ENNReal.ofReal_pos.mpr hb⟩
  rw [IsRiemannianManifold.out («I» := 𝓘(ℝ,G))] at hxy
  obtain ⟨γ,hx,hy,hs,hl⟩ := exists_lt_of_riemannianEDist_lt hxy
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one
    ((show Continuous (fun z : M ↦ edist x z) from continuous_const.edist continuous_id).comp_continuousOn
      hs.continuousOn) (show ENNReal.ofReal a ∈ Icc (edist x (γ 0)) (edist x (γ 1))
        from by rw [hx,hy,edist_self]; exact ⟨zero_le,(not_le.mp h).le⟩)
  change edist x (γ t) = ENNReal.ofReal a at he
  refine ⟨γ t,he.le,?_⟩
  have h₁ := riemannianEDist_le_pathELength
    (hs.mono (Icc_subset_Icc le_rfl ht.2)) hx rfl ht.1
  have h₂ := riemannianEDist_le_pathELength
    (hs.mono (Icc_subset_Icc ht.1 le_rfl)) rfl hy ht.2
  have h₃ := lt_of_le_of_lt (add_le_add h₁ h₂)
    (by rw [pathELength_add ht.1 ht.2]; exact hl : _ < ENNReal.ofReal (a+b))
  rw [← IsRiemannianManifold.out,← IsRiemannianManifold.out,he,ENNReal.ofReal_add ha hb.le,
    ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top] at h₃
  exact h₃

theorem component_split (h : Split M) (x : M) :
    letI := metricSpaceEMetricBall x ⊤
    RiemannianCutoff.Subdivision (eball x ⊤) := by
  let := metricSpaceEMetricBall x ⊤
  intro y z a b ha hb hy
  have he : edist y.val z.val < ENNReal.ofReal (a + b) := by
    change edist y z < _
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hy
  obtain ⟨v,hv,hd⟩ := h _ _ a b ha hb he
  have hx : v ∈ eball x ⊤ := by
    rw [mem_eball,edist_comm]
    exact (edist_triangle _ y.val _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨by rw [edist_comm]; exact y.property,hv.trans_lt ENNReal.ofReal_lt_top⟩)
  let w : eball x ⊤ := ⟨v,hx⟩
  refine ⟨w,(ENNReal.ofReal_le_ofReal_iff ha).mp ?_,(ENNReal.ofReal_lt_ofReal_iff hb).mp ?_⟩
  · rw [← edist_dist]; exact hv
  · rw [← edist_dist]; exact hd

end ANNS.ChapterIII.ExtendedCutoff
