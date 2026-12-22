module

public import ANNS.ChapterIII.PerezOddMontel
public import ANNS.ChapterIII.PerezHausdorff

/-! # ANNS III.3.23(i). Moving omitted values and convergence of local inverses

Near each image point of a univalent limit, the approximants eventually
cover a fixed neighborhood with preimages close to the limiting preimage.
This excludes the entire Hausdorff limit of the omitted compacta.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {h : ℕ → OpenPartialHomeomorph ℂ ℂ} {f : ℂ → ℂ} {z : ℂ}
    {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}

theorem exterior_local_coverage {s : Set ℂ} (hs : s ∈ 𝓝 z) (hz : 1 < ‖z‖)
    (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (hf : AnalyticOnNhd ℂ f {x : ℂ | 1 < ‖x‖})
    (hi : InjOn f {x : ℂ | 1 < ‖x‖})
    (ht : TendstoLocallyUniformlyOn (fun i x => h i x) f atTop {x : ℂ | 1 < ‖x‖}) :
    ∃ δ > 0, ∀ᶠ i in atTop, ball (f z) δ ⊆ h i '' ((h i).source ∩ s) := by
  let U := {x : ℂ | 1 < ‖x‖}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_norm
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (ho.mem_nhds hz) hs)
  have hu : closedBall z r ⊆ U := hb.trans inter_subset_left
  have hc : sphere z r ⊆ U := sphere_subset_closedBall.trans hu
  obtain ⟨a,ha,hm⟩ := (isCompact_sphere z r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    (f := fun x => ‖f x - f z‖) ((hf.continuousOn.mono hc).sub continuousOn_const).norm
  have hn : a ≠ z := by intro e; rw [e] at ha; simp at ha; exact hr.ne ha
  let ε := dist (f a) (f z)
  have he : 0 < ε := dist_pos.mpr (fun e => hn (hi (hc ha) hz e))
  have t := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp ht _ hu (isCompact_closedBall _ _)
  refine ⟨ε/10, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp t (ε/10) (by positivity)] with i hti y hy
  have hU : U ⊆ (h i).source := fun _ hx => (hh i).toExterior.source_iff.mpr hx
  have hb' := hu.trans hU
  have hd : DiffContOnCl ℂ (h i) (ball z r) := by
    refine ⟨(hh i).regular.differentiableOn.mono (ball_subset_closedBall.trans hb'),
      (hh i).regular.continuousOn.mono ?_⟩
    rwa [closure_ball z hr.ne']
  have hz' := hti z (mem_closedBall_self hr.le)
  have hsep (x : ℂ) (hx : x ∈ sphere z r) : ε / 2 ≤ ‖h i x - h i z‖ := by
    have hx' := hti x (sphere_subset_closedBall hx)
    have h₁ := dist_triangle (f x) (h i x) (f z)
    have h₂ := dist_triangle (h i x) (h i z) (f z)
    rw [dist_comm (h i z)] at h₂
    rw [← dist_eq_norm]
    have h₃ : ε ≤ dist (f x) (f z) := by
      unfold ε
      rw [dist_eq_norm,dist_eq_norm]
      exact hm hx
    linarith
  have hy' : y ∈ ball (h i z) (ε / 2 / 2) := by
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y (f z) (h i z)]
  obtain ⟨x,hx,hxy⟩ := hd.ball_subset_image_closedBall hr hsep
    (Uniformization.varies ho ((h i).injOn.mono hU) hz) hy'
  exact ⟨x,⟨hb' hx,(hb hx).2⟩,hxy⟩

/-- No fixed point in the approximating omitted sets is needed. -/
theorem exterior_limit_avoids (hk : Tendsto K atTop (𝓝 L))
    (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (hf : AnalyticOnNhd ℂ f {x : ℂ | 1 < ‖x‖})
    (hi : InjOn f {x : ℂ | 1 < ‖x‖})
    (ht : TendstoLocallyUniformlyOn (fun i x => h i x) f atTop {x : ℂ | 1 < ‖x‖}) :
    MapsTo f {x : ℂ | 1 < ‖x‖} (L : Set ℂ)ᶜ := by
  intro z hz hL
  obtain ⟨δ,hδ,hd⟩ := exterior_local_coverage univ_mem hz hh hf hi ht
  obtain ⟨i,hcov,hdist⟩ := (hd.and (Metric.tendsto_nhds.mp hk δ hδ)).exists
  have had := ANNS.HausdorffCompacts.mem_admissibleRadii_of_dist_lt hdist
  obtain ⟨y,hy,hnear⟩ := (infDist_lt_iff (K i).nonempty).mp (had.2.2 (f z) hL)
  obtain ⟨x,hx,rfl⟩ := hcov (mem_ball.mpr ((dist_comm _ _).trans_lt hnear))
  have hnot := (h i).map_source hx.1
  rw [(hh i).target] at hnot
  exact hnot hy

/-- Evaluation of the inverses is stable even when the target point varies. -/
theorem exterior_inverse_convergence {y : ℕ → ℂ} (hy : Tendsto y atTop (𝓝 (f z)))
    (hz : 1 < ‖z‖) (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (hf : AnalyticOnNhd ℂ f {x : ℂ | 1 < ‖x‖})
    (hi : InjOn f {x : ℂ | 1 < ‖x‖})
    (ht : TendstoLocallyUniformlyOn (fun i x => h i x) f atTop {x : ℂ | 1 < ‖x‖}) :
    Tendsto (fun i => (h i).symm (y i)) atTop (𝓝 z) := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨δ,hδ,hd⟩ := exterior_local_coverage hs hz hh hf hi ht
  filter_upwards [hd,hy.eventually (ball_mem_nhds _ hδ)] with i hcov hyi
  obtain ⟨x,hx,hxy⟩ := hcov hyi
  change (h i).symm (y i) ∈ s
  rw [← hxy,(h i).left_inv hx.1]
  exact hx.2

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
