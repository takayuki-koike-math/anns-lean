module

public import ANNSUedaBridge.TubeDomain

/-! # ANNS IV.1.38. Equation charts from any local defining cover. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Oka.Stein
open Oka.AnalyticSheaf (in_coordinates holNear_of_open chart_inverse_tendsto)
namespace Shrinking
variable {p : X}

namespace Tube
variable {J : Type} {Ω : Set X}

/-- Choose one compact coordinate polydisc inside a prescribed equation chart. -/
theorem choose (A : Cover C J Ω) (x : C) :
    ∃ T : Tube C, x.val ∈ T.carrier ∧ ‖T.shift x.val‖ < T.R / 2 := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp (A.covers x.property)
  let e := chartAt (ℂ × ℂ) x.val
  have hx : x.val ∈ e.source := mem_chart_source _ _
  have ht : e.target ∩ e.symm ⁻¹' (A.domain j) ∈ 𝓝 (e x.val) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((chart_inverse_tendsto hx).eventually ((A.isOpen j).eventually_mem hj))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  let K := Metric.closedBall (e x.val) r
  let D := e.symm '' K
  have hk : K ⊆ e.target := fun _ h => (hs h).1
  have hD : IsCompact D :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hk)
  have he : D ⊆ e.source := image_subset_iff.mpr fun _ h => e.map_target (hk h)
  have hf : D ⊆ A.domain j := image_subset_iff.mpr fun _ h => (hs h).2
  have hm (z : X) (h : z ∈ D) (hz : ‖e z - e x.val‖ < r) : z ∈ interior D := by
    rw [mem_interior_iff_mem_nhds]
    have ht : e z ∈ Metric.ball (e x.val) r := by rwa [Metric.mem_ball,dist_eq_norm]
    have h1 := e.open_source.mem_nhds (he h)
    filter_upwards [h1,(e.continuousOn.continuousAt h1).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds ht)] with y hy hy'
    exact ⟨e y,Metric.ball_subset_closedBall hy',e.left_inv hy⟩
  let T : Tube C :=
    ⟨x.val,r,hr,D,hD,he,hm,A.coord j,
      fun _ h => (A.holomorphic j).contMDiffAt ((A.isOpen j).mem_nhds (hf h)),
      fun _ h => A.zero_iff j _ (hf h)⟩
  refine ⟨T,⟨e x.val,Metric.mem_closedBall_self hr.le,e.left_inv hx⟩,?_⟩
  change ‖e x.val - e x.val‖ < r / 2
  rw [sub_self,norm_zero]
  exact half_pos hr

end Tube
end Shrinking

end
end ANNS.ChapterIV.JetTopology
