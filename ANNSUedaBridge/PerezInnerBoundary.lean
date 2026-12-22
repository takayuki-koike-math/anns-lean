module

public import ANNSUedaBridge.PerezInnerRim

/-! # Extending the exterior chart of an analytic disk

On the outer collar the inverse change of circle coordinates agrees with
the inverse disk chart composed with the exterior chart. Composing it with
the disk chart continues the latter up to and across the circle.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace ANNS.ChapterIII.Dynamics.Perez

variable {K : Set ℂ} {h φ f : OpenPartialHomeomorph ℂ ℂ}
  {W G : ℂ → ℂ} {g : Circle ≃ₜ Circle} {r s : ℝ}

/-- The exterior chart of the image of a closed disk under a biholomorphic
chart continues through the circle. The displayed boundary identity fixes
the convention for the change of coordinates η. -/
theorem ExteriorHolomorphic.disk_boundary (hh : ExteriorHolomorphic K h)
    (hd : closedBall (0 : ℂ) 1 ⊆ φ.source) (hi : φ '' closedBall (0 : ℂ) 1 = K)
    (ha : AnalyticOnNhd ℂ φ (closedBall (0 : ℂ) 1)) (hb : AnalyticOnNhd ℂ φ.symm K) :
    ∃ (η : Circle ≃ₜ Circle) (ho : PreservesUnitOrientation η) (W : ℂ → ℂ) (s : ℝ),
      Collar.RealAnalytic η ho ∧ 1 < s ∧
      (∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < s → W z = h z) ∧
      (∀ y : Circle, AnalyticAt ℂ W y) ∧ (∀ y : Circle, W (η y) = φ y) := by
  obtain ⟨η,p,_,H,_,b,hp,_,hH,_,t⟩ := diskExteriorChart_holomorphic.change_homeomorph
    hh (isCompact_closedBall _ _) ⟨0,mem_closedBall_self zero_le_one⟩ hd hi ha hb
  let W : ℂ → ℂ := fun w => φ (H w)
  refine ⟨η,p,W,b,hp,t.width,?_,?_,?_⟩
  · intro z hz hz'
    have h₁ : h z ∈ φ.target := (t.domain z hz hz').2.1
    have h₂ : H z = φ.symm (h z) := t.agrees z hz hz'
    exact (congrArg φ h₂).trans (φ.right_inv h₁)
  · intro y
    have hm : H y ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall,dist_zero_right,t.norm y]
    exact (ha _ hm).comp (hH.hol y)
  · intro y
    change φ (H (η y)) = φ y
    rw [hH.agrees,η.symm_apply_apply]

/-- Passing to the boundary in the exterior action. We use one-sided radial
limits and require only continuity of the extended exterior chart here. -/
theorem ExteriorHolomorphic.boundary_action (hh : ExteriorHolomorphic K h)
    (hk : IsCompact K) (hn : K.Nonempty) (hs : K ⊆ f.source) (hi : f '' K = K)
    (hG : Collar.Extends g G) (hr : 1 < r)
    (hg : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z)))
    (hw : 1 < s) (he : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < s → W z = h z)
    (hc : ∀ y : Circle, ContinuousAt W (y:ℂ)) (hy : ∀ y : Circle, W y ∈ K)
    (y : Circle) : W (g y) = f (W y) := by
  let p : ℝ → ℂ := fun t => (t:ℂ)*y
  have hp : Tendsto p (𝓝[>] 1) (𝓝 (y:ℂ)) := by
    have hc' : Continuous p := by unfold p; fun_prop
    simpa [p] using (hc'.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  have ht : Tendsto (G ∘ p) (𝓝[>] 1) (𝓝 (g y : ℂ)) := by
    rw [← hG.agrees y]
    exact (hG.hol y).continuousAt.tendsto.comp hp
  have h₁ := (hc (g y)).tendsto.comp ht
  have h₂ := (f.continuousAt (hs (hy y))).tendsto.comp ((hc y).tendsto.comp hp)
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  obtain ⟨b,hb,hb'⟩ := hh.toExterior.lemma_3_21_iii hk hn hs hi zero_lt_one
  have hi₁ : ∀ᶠ t : ℝ in 𝓝[>] 1, ‖p t‖ < min b (min r s) :=
    hp.norm.eventually (gt_mem_nhds ((Circle.norm_coe y).trans_lt (lt_min hb (lt_min hr hw))))
  have hi₂ : ∀ᶠ t : ℝ in 𝓝[>] 1, ‖G (p t)‖ < s :=
    ht.norm.eventually (gt_mem_nhds ((Circle.norm_coe (g y)).trans_lt hw))
  filter_upwards [self_mem_nhdsWithin,hi₁,hi₂] with t htp htm hts
  change 1 < t at htp
  have hpt : 1 < ‖p t‖ := by
    simpa [p,norm_mul,abs_of_pos (zero_lt_one.trans htp)] using htp
  obtain ⟨hpb,hpr'⟩ := lt_min_iff.mp htm
  obtain ⟨hpr,hps⟩ := lt_min_iff.mp hpr'
  obtain ⟨_,_,hm,ho,_⟩ := hb' (p t) hpt hpb
  have htop : 1 < ‖G (p t)‖ := by rw [hg _ hpt hpr]; exact ho
  change f (W (p t)) = W (G (p t))
  rw [he _ htop hts,he _ hpt hps,hg _ hpt hpr,h.right_inv hm]

end ANNS.ChapterIII.Dynamics.Perez
