module

public import ANNS.ChapterIII.EuclideanBallHull

/-! # ANNS III.2.117. Holomorphic convexity for the sum-of-squares ball in any dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Domains
open Coherence
set_option backward.defeqAttrib.useBackward true

open Oka.Stein

theorem closed_sublevel (n : ℕ) (c : ℝ) :
    IsCompact {z : H n | FubiniStudy.sq z ≤ c} := by
  apply (isCompact_closedBall (0 : H n) (Real.sqrt c)).of_isClosed_subset
    (isClosed_le FubiniStudy.smooth_sq.continuous continuous_const)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact Real.le_sqrt_of_sq_le ((Plurisubharmonic.Mollifier.norm_bound z).trans hz)

theorem sublevel_in_ball {R c : ℝ} (hc : c < R^2) :
    IsCompact {z : ball n R | FubiniStudy.sq z.val ≤ c} := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [show Subtype.val '' {z : ball n R | FubiniStudy.sq z.val ≤ c} =
      {z : H n | FubiniStudy.sq z ≤ c} from ?_]
  · exact closed_sublevel n c
  ext z
  exact ⟨fun ⟨_,h,e⟩ ↦ e ▸ h,fun h ↦ ⟨⟨z,lt_of_le_of_lt h hc⟩,h,rfl⟩⟩

theorem ball_convex (n : ℕ) (R : ℝ) : Cartan.DomainConvex (ball n R) := by
  apply Cartan.domain_convex_iff.mpr
  intro K hK
  rcases K.eq_empty_or_nonempty with e | h
  · subst K
    have he : HolomorphicHull (H n) (ball n R) ∅ = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have h := hx (probe x.val) (probe x.val).contMDiff.contMDiffOn (-1) (by simp)
      exact (not_le.mpr (by linarith [norm_nonneg (probe x.val x.val)] :
        (-1 : ℝ) < ‖probe x.val x.val‖)) h
    rw [he]
    exact isCompact_empty
  obtain ⟨x,_,hx⟩ := hK.exists_isMaxOn h
    (FubiniStudy.smooth_sq.continuous.comp continuous_subtypeVal).continuousOn
  apply (sublevel_in_ball (n := n) (R := R) (c := FubiniStudy.sq x.val) x.property
    ).of_isClosed_subset (hull_closed _)
  exact fun _ hy ↦ in_sublevel (fun _ hz ↦ hx hz) hy

end Domains

end ANNS.ChapterIII.ComplexGeometry
