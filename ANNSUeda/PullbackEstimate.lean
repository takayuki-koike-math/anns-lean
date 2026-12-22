module

public import ANNSUeda.Normal

/-! # ANNS IV.8.13. Pullback preserves upper distance estimates without injectivity. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


namespace SmallDivisor

theorem upper {G H : Type} [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] [CompactSpace H]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : G →* H} (D : ExponentialPullbackData f E F) :
    ∃ K : ℝ,0 < K ∧ ∀ g,dist 1 (f g) ≤ K * dist 1 g := by
  obtain ⟨R,hR,hb⟩ := compact_distance_bound (H := H)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (D.isOpen.mem_nhds D.identity_mem)
  let L := D.linear.toContinuousLinearMap
  refine ⟨max ‖L‖ (R / ε),lt_max_of_lt_right (div_pos hR hε),?_⟩
  intro g
  by_cases hg : dist 1 g < ε
  · have he := hball (show g ∈ Metric.ball 1 ε from (dist_comm g 1).trans_lt hg)
    rw [D.target_norm g he,D.source_norm g he]
    exact (L.le_opNorm (D.coord g)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact (hb _).trans ((div_mul_cancel₀ R hε.ne').ge.trans
    (mul_le_mul (le_max_right _ _) (not_lt.mp hg) hε.le
      ((div_pos hR hε).le.trans (le_max_right _ _))))

theorem descend {G H : Type} [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] (f : G →* H) {x : G} (h : Ordinary.IsDiophantine (f x))
    (hK : ∃ K : ℝ,0 < K ∧ ∀ g,dist 1 (f g) ≤ K * dist 1 g) :
    Ordinary.IsDiophantine x := by
  obtain ⟨c,α,hc,hα,hl⟩ := h
  obtain ⟨K,hK,hu⟩ := hK
  refine ⟨c/K,α,div_pos hc hK,hα,fun n hn => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hK,mul_comm _ K]
  have hh := hl n hn
  rw [← map_pow] at hh
  exact hh.trans (hu _)

theorem refinement {Y Z J K : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {U : J → Set Y} {V : K → Set Z} (P : Flat.Refinement U V)
    (d : Flat.EuclideanClassMetric U) (e : Flat.EuclideanClassMetric V)
    (a : Flat.Class U) (h : letI := e.metric; Ordinary.IsDiophantine (P.pullClass U V a)) :
    letI := d.metric; Ordinary.IsDiophantine a := by
  let _ := d.metric
  let _ := e.metric
  let _ := e.compact
  have hf : Continuous (P.pullClass U V) := by
    change @Continuous _ _ d.metric.toUniformSpace.toTopologicalSpace
      e.metric.toUniformSpace.toTopologicalSpace _
    have hd : d.metric.toUniformSpace.toTopologicalSpace = Flat.classTopology U :=
      d.natural_topology
    have he : e.metric.toUniformSpace.toTopologicalSpace = Flat.classTopology V :=
      e.natural_topology
    rw [hd,he]
    exact P.continuous_pullClass _ _
  obtain ⟨L⟩ := Background.flatHomExponential_proved Y Z J K U V d e (P.pullClass U V) hf
  exact descend _ h (upper L)

end SmallDivisor

end
end ANNS.ChapterIV.SmoothCurve
