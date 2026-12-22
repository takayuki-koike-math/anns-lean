module

public import ANNSUedaBridge.TransferUniform
public import ANNSUedaBridge.RotationMontel

/-! # ANNS III.3.12. Equivalence of confined iterates and linearization. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Transfer
variable {r R δ s : ℝ} {a b c z w : ℂ} {f g : ℂ → ℂ} {n m : ℕ} {F : ℂ × ℂ → ℂ}


theorem confined_of_linearizing {μ : ℂ} (ha : AnalyticAt ℂ f 0) (hu : ‖μ‖ = 1)
    (hg : Linearizing f μ g) (hR : 0 < R) :
    ∃ δ, 0 < δ ∧ δ ≤ R ∧ Confined f δ R := by
  obtain ⟨H,r,_,d,hs⟩ := rotation_model ha hu hg (ball_mem_nhds 0 hR)
  obtain ⟨s,hp,h⟩ := Metric.mem_nhds_iff.mp (d.closed_disc_mem le_rfl d.radius)
  refine ⟨min s R,lt_min hp hR,min_le_right _ _,?_⟩
  intro n x hx
  exact hs ((d.closed_bijective le_rfl).mapsTo.iterate n (h (ball_subset_ball
    (min_le_left _ _) hx)))

theorem Confined.stable {G : Germ} (h : Confined G.e δ R)
    (hδ : 0 < δ) (hf : DifferentiableOn ℂ G.e (ball 0 R)) : G.Stable := by
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (G.e.open_source.mem_nhds G.zero) (closedBall_mem_nhds (0 : ℂ) zero_lt_one))
  have ht : ∀ᶠ w : ℂ in 𝓝 0, R / δ * ‖w‖ < ε := by
    have t : Tendsto (fun w : ℂ => R / δ * ‖w‖) (𝓝 0) (𝓝 0) := by
      simpa using ((continuousAt_id (x := (0 : ℂ))).norm.tendsto.const_mul (R / δ))
    exact t.eventually (gt_mem_nhds hε)
  filter_upwards [ht,ball_mem_nhds _ hδ] with w hw hw'
  intro n
  obtain ⟨h₁,h₂⟩ := hs (mem_ball_zero_iff.mpr ((h.small hf G.fixed n hw').trans_lt hw))
  exact ⟨h₁,mem_closedBall_zero_iff.mp h₂⟩

theorem Confined.linearizes (h : Confined f δ R) (hp : 0 < δ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hz : f 0 = 0)
    (hu : ‖deriv f 0‖ = 1) : ∃ g, Linearizing f (deriv f 0) g := by
  obtain ⟨G,rfl⟩ := Germ.represents (hf.analyticOnNhd isOpen_ball _ (mem_ball_self hR))
    hz (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  exact (linearizable_iff G).mp (G.linearizable_of_stable (h.stable hp hf) hu)

end Transfer
end
end ANNS.ChapterIII.Dynamics
