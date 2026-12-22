module

public import ANNS.ChapterIII.RadialContinuation

/-! # ANNS §2.10. The hull retains the common radius of interior balls -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Radial

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Oka.Stein Oka.Grauert Oka.Grauert.Convexity Metric Filter
variable {U V : Set (H n)} {z : H n}
open ANNS.ChapterIII.Hartogs
variable {f : H n → ℂ} {x y u : H n} {r R : ℝ} {K : Set Ω}

theorem radius (q : DomainOfHolomorphy Ω) (c : IsCompact K)
    (j : cthickening r (carrier K) ⊆ Ω) {x : Ω} (i : x ∈ hull K) (t : 0 < r) :
    ball x.val r ⊆ Ω := by
  have d : ¬ (ball x.val r ∩ frontier (Ω : Set (H n))).Nonempty := by
    intro b
    obtain ⟨f,p,e⟩ := q _ isOpen_ball (isConnected_ball t) b _
      ⟨mem_ball_self t,x.property⟩
    exact e ⟨continuation f x.val,continuation_analytic p c j i,
      continuation_on_component p c j i t⟩
  apply (isConnected_ball t).isPreconnected.subset_of_closure_inter_subset Ω.isOpen
    ⟨x.val,mem_ball_self t,x.property⟩
  intro y hy
  exact by_contra fun a => d ⟨y,hy.2,by rw [Ω.isOpen.frontier_eq]; exact ⟨hy.1,a⟩⟩

theorem bounded (c : IsCompact K) : Bornology.IsBounded (carrier (hull K)) := by
  obtain ⟨B,b⟩ := c.exists_bound_of_continuousOn continuous_subtypeVal.continuousOn
  apply (Metric.isBounded_iff_subset_closedBall (0 : H n)).mpr
  refine ⟨max B 0,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (le_max_right B 0)).mpr fun i => ?_
  let f : H n →L[ℂ] ℂ := ContinuousLinearMap.proj i
  exact hx (Oka.AnalyticSheaf.sectionOfAnalytic Ω ⊤ f (fun z _ => f.analyticAt z))
    _ (fun y hy => (norm_le_pi_norm y.val i).trans ((b y hy).trans (le_max_left _ _)))

theorem closed_of_room {S : Set Ω} (a : IsClosed S) (t : 0 < r)
    (h : ∀ x ∈ S, ball x.val r ⊆ Ω) : IsClosed (carrier S) := by
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨_,⟨x,i,rfl⟩,d⟩ := Metric.mem_closure_iff.mp hz r t
  have j := h x i (mem_ball.mpr d)
  refine ⟨⟨z,j⟩,?_,rfl⟩
  rw [← a.closure_eq,Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  exact hz

theorem compact_hull (q : DomainOfHolomorphy Ω) (c : IsCompact K) :
    IsCompact (hull K) := by
  have k : IsCompact (carrier K) := c.image continuous_subtypeVal
  have e : carrier K ⊆ Ω := by rintro _ ⟨x,_,rfl⟩; exact x.property
  obtain ⟨r,t,j⟩ := k.exists_cthickening_subset_open Ω.isOpen e
  exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (isCompact_iff_isClosed_bounded.mpr
    ⟨closed_of_room ((Oka.Stein.manifold (H n) Ω).hull_closed K) t
      (fun _ i => radius q c j i t),bounded c⟩)

end ANNS.ChapterIII.Cartan.Radial
