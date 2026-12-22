module

public import ANNSUedaBridge.DynamicsLeadingTerm

/-! # ANNS III.3.8. Local logarithms of normalized leading factors -/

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

variable {f g h : ℂ → ℂ} {a c z μ : ℂ} {m n d : ℕ}


theorem normalized_log (hb : AnalyticAt ℂ g 0) (h0 : g 0 = a) (ha : a ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), g z = a * Complex.exp (u z) := by
  let s := fun z => g z / a
  have he : s 0 = 1 := by simp [s,h0,div_self ha]
  have h : AnalyticAt ℂ s 0 := hb.div analyticAt_const ha
  refine ⟨fun z => Complex.log (s z),h.clog (by simp [he]),by simp [he],?_⟩
  filter_upwards [h.continuousAt.eventually_ne (he.trans_ne one_ne_zero)] with z hz
  rw [Complex.exp_log hz]
  unfold s
  field_simp

theorem log_exp_near (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), Complex.log (Complex.exp (f z)) = f z := by
  have t : Tendsto (fun z => (f z).im) (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa only [ContinuousAt,comp_def,h0,Complex.zero_im] using
      (Complex.continuous_im.continuousAt.comp ha.continuousAt)
  filter_upwards [t.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos)
    Real.pi_pos)] with z hz
  exact Complex.log_exp hz.1 hz.2.le

theorem Leading.log_form (hf : Leading f d a) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), f z = a * z^d * Complex.exp (u z) := by
  obtain ⟨b,hb,h0,e⟩ := (leading_iff hf.1).mp hf
  obtain ⟨u,hu,uz,he⟩ := normalized_log hb h0 hf.1
  refine ⟨u,hu,uz,?_⟩
  filter_upwards [e,he] with z hz he'
  rw [hz,he']
  ring

theorem first_log (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (hg : deriv h 0 = c) (hc : c ≠ 0) :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s 0 ∧ s 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), h z = c * z * Complex.exp (s z) := by
  obtain ⟨s,hs,u,e⟩ := normalized_log (hh.dslope 0) (show dslope h 0 0 = c by rwa [dslope_same]) hc
  refine ⟨s,hs,u,?_⟩
  filter_upwards [e] with z hz
  have he := Jet.slope h z
  rw [h0,sub_zero,hz] at he
  rw [← he]
  ring

end
end ANNS.ChapterIII.Dynamics
