module

public import ANNSUedaBridge.BrjunoSufficiency
public import ANNSUedaBridge.DynamicsDiophantineCycles

/-! # ANNS III.3.12,14–15. Siegel discs and failure of (255) on the universal exceptional set. -/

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

open SmallCycles
variable {θ : ℝ} {d : ℕ} {f : ℂ → ℂ}

theorem IsBrjuno.germ (b : IsBrjuno θ) (h : Irrational θ) (G : Germ)
    (he : G.multiplier = rot θ) : G.Linearizable := by
  rw [linearizable_iff,he]
  exact (remark_3_12_sufficient h b (G.regular _ G.zero) G.fixed
    (he.trans (rot_real θ))).imp fun _ w => w.1

theorem IsBrjuno.disc (b : IsBrjuno θ) (h : Irrational θ)
    (hf : AnalyticAt ℂ f 0) (hz : f 0 = 0) (hd : deriv f 0 = rot θ)
    {S : Set ℂ} (hs : S ∈ 𝓝 (0:ℂ)) :
    ∃ (H : Germ) (r : ℝ), RotationModel f (rot θ) H r ∧ H.e '' closedBall 0 r ⊆ S := by
  obtain ⟨g,hg,_⟩ := remark_3_12_sufficient h b hf hz (hd.trans (rot_real θ))
  obtain ⟨H,r,_,t,u⟩ := rotation_model hf (rot_norm _) hg hs
  exact ⟨H,r,t,u⟩

theorem IsBrjuno.not_cremer (b : IsBrjuno θ) (h : Irrational θ) (hd : 2 ≤ d)
    {A : ℝ} (ha : 1 < A) : ¬ Cremer d A (rot θ) := by
  intro he
  obtain ⟨_,G,_,hg,hn⟩ := proposition_3_14 (monomial_normalized (rot θ) hd)
    (rot_norm _) ((irrational_iff θ).mpr h) ha he
  exact hn (b.germ h G hg)

theorem divergence_of_universal (u : (θ : Angles) ∈ universal) : ¬ IsBrjuno θ :=
  fun b => b.not_cremer ((irrational_iff θ).mp u.1) le_rfl one_lt_two (u.2 _ le_rfl _ one_lt_two)

end
end ANNS.ChapterIII.Dynamics
