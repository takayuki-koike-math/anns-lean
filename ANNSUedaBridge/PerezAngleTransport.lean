module

public import ANNSUedaBridge.PerezDiscLimitOrbits
public import ANNSUedaBridge.PerezInnerRim

/-! # ANNS III.3.30. Changing the exterior coordinate in (266) -/

@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez

variable {K : Set ℂ} {θ : ℝ} {u v f : OpenPartialHomeomorph ℂ ℂ}
    {a g : Circle ≃ₜ Circle} {A G : ℂ → ℂ} {s r : ℝ}

/-- The traces in two exterior charts are conjugate by a change of
coordinates on the circle, even for a compactum with rough boundary. -/
theorem exterior_semiconj (hu : ExteriorHolomorphic K u) (hv : ExteriorHolomorphic K v)
    (hk : SiegelCompactum f K)
    (hA : Collar.Extends a A) (hs : 1 < s)
    (ha : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < s → A z = u.symm (f (u z)))
    (hG : Collar.Extends g G) (hr : 1 < r)
    (hg : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = v.symm (f (v z))) :
    ∃ η : Circle ≃ₜ Circle, PreservesUnitOrientation η ∧ Semiconj η a g := by
  let e := OpenPartialHomeomorph.ofSet (univ : Set ℂ) isOpen_univ
  have hsrc : K ⊆ e.source := subset_univ K
  have he : e '' K = K := image_id K
  have h1 : AnalyticOnNhd ℂ e K := fun _ _ => analyticAt_id
  have h2 : AnalyticOnNhd ℂ e.symm K := fun _ _ => analyticAt_id
  obtain ⟨η,hη,W,_,d,_,_,hw,_,b,_⟩ :=
    hu.change_homeomorph hv hk.compact hk.connected.nonempty hsrc he h1 h2
  have hb : 1 < d := b.width
  obtain ⟨δ,hδ,hc⟩ := hu.toExterior.lemma_3_21_iii hk.compact hk.connected.nonempty
    hk.branches.source hk.invariant (sub_pos.mpr hb)
  refine ⟨η,hη,?_⟩
  intro y
  apply Subtype.ext
  let p : ℝ → ℂ := fun t => (t:ℂ) * y
  have hp : Tendsto p (𝓝[>] 1) (𝓝 (y:ℂ)) := by
    have hcont : Continuous p := by unfold p; fun_prop
    simpa [p] using (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  have ta : Tendsto (A ∘ p) (𝓝[>] 1) (𝓝 (a y : ℂ)) := by
    rw [← hA.agrees y]
    exact (hA.hol y).continuousAt.tendsto.comp hp
  have tw : Tendsto (W ∘ p) (𝓝[>] 1) (𝓝 (η y : ℂ)) := by
    rw [← hw.agrees y]
    exact (hw.hol y).continuousAt.tendsto.comp hp
  rw [← hw.agrees (a y),← hG.agrees (η y)]
  apply tendsto_nhds_unique ((hw.hol (a y)).continuousAt.tendsto.comp ta)
  apply ((hG.hol (η y)).continuousAt.tendsto.comp tw).congr'
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 1, ‖p t‖ < min d (min s δ) :=
    hp.norm.eventually (gt_mem_nhds ((Circle.norm_coe y).trans_lt (lt_min hb (lt_min hs hδ))))
  have hsmall' : ∀ᶠ t : ℝ in 𝓝[>] 1, ‖W (p t)‖ < r :=
    tw.norm.eventually (gt_mem_nhds ((Circle.norm_coe (η y)).trans_lt hr))
  filter_upwards [self_mem_nhdsWithin,hsmall,hsmall'] with t ht ht' ht''
  change 1 < t at ht
  have hp' : 1 < ‖p t‖ := by
    simpa [p,norm_mul,abs_of_pos (zero_lt_one.trans ht)] using ht
  obtain ⟨hd,h⟩ := lt_min_iff.mp ht'
  obtain ⟨hsa,hc'⟩ := lt_min_iff.mp h
  obtain ⟨_,_,htarget,hl,hh⟩ := hc _ hp' hc'
  obtain ⟨_,_,hm,hw'⟩ := b.domain _ hp' hd
  have eq1 : v (W (p t)) = u (p t) := by
    rw [b.agrees _ hp' hd]
    exact v.right_inv hm
  change G (W (p t)) = W (A (p t))
  rw [hg _ hw' ht'',eq1,ha _ hp' hsa,b.agrees _ hl (by linarith only [hh]),
    u.right_inv htarget]
  rfl

/-- Comparison (266) applies in particular to the normalized exterior
map chosen for the harmonic measure of III.3.29. -/
theorem ExternalAngle.in_chart (hθ : ExternalAngle f K θ)
    (hk : SiegelCompactum f K) (hv : ExteriorHolomorphic K v)
    (g : Circle ≃ₜ Circle) (G : ℂ → ℂ) (r : ℝ) (ho : PreservesUnitOrientation g)
    (hr : 1 < r) (hG : Collar.Extends g G)
    (hg : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = v.symm (f (v z))) :
    unitRotationNumber ho = (θ : AddCircle (1:ℝ)) := by
  obtain ⟨u,a,A,_,s,pa,hu,hs,hA,_,ha,h⟩ := hθ
  obtain ⟨η,pη,hη⟩ := exterior_semiconj hu hv hk hA hs ha hG hr hg
  exact (lemma_3_2_unit_conjugacy pa ho pη hη).trans h

end ANNS.ChapterIII.Dynamics.Perez
