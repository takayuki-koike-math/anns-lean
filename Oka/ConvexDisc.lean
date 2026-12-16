module

public import Oka.ConvexPiece

/-! The open polydisc is Stein. Arbitrary real radii and empty polydiscs are allowed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

theorem compact_inside (hk : IsCompact K) (hu : K ⊆ U) :
    IsCompact ((Subtype.val : U → X) ⁻¹' K) := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_val])]

theorem disc (r : I → ℝ) :
    IsStein (manifold (I → ℂ) (polydisc 0 r)) := by
  let D := polydisc (0 : I → ℂ) r
  let B := manifold (I → ℂ) D
  apply (domain_presentation D).stein
  intro L hL
  have ht (i : I) : ∃ a : ℝ, a < r i ∧ ∀ x ∈ L, ‖x.val i‖ ≤ a := by
    by_cases h : L.Nonempty
    · obtain ⟨p,_,hp⟩ := hL.exists_isMaxOn h
        ((continuous_apply i).comp continuous_subtypeVal).norm.continuousOn
      refine ⟨‖p.val i‖,?_,fun _ hx => hp hx⟩
      have d : p.val ∈ polydisc (0 : I → ℂ) r := p.property
      simpa only [Metric.mem_ball,Pi.zero_apply,dist_zero_right] using! d i
    exact ⟨r i - 1,by linarith,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose a ha he using ht
  let K := closedPoly (ContinuousLinearEquiv.refl ℂ (I → ℂ)) 0 a
  have hk : IsCompact K := (closedPoly_brick _ _ _).compact
  have hK : K ⊆ D := fun z hz i => Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp (hz i)).trans_lt (ha i))
  apply (compact_inside hk hK).of_isClosed_subset (B.hull_closed L)
  intro x hx i
  let s : B.Global := sectionOfAnalytic D ⊤ (fun z => z i)
    (fun z _ => (ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).analyticAt z)
  apply Metric.mem_closedBall.mpr
  change dist (x.val i) 0 ≤ a i
  rw [dist_zero_right]
  exact hx s (a i) (he i)
end Oka.Grauert.Convexity
