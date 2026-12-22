module

public import ANNS.ChapterIII.RiemannMapInitial
public import ANNS.ChapterIII.RiemannMapOnto
public import ANNS.ChapterIII.RiemannMapInverse
public import ANNS.ChapterIII.Biholomorphic

/-! # ANNS III.2.176. The Riemann mapping theorem for plane domains. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

theorem image_open (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hi : InjOn f U) :
    IsOpen (f '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact open_map ho hf hi hx (image_mem_map (ho.mem_nhds hx))

theorem biholomorphic (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hi : InjOn f U) :
    Biholomorphic f (invFunOn f U) U (f '' U) := by
  have he := hi.leftInvOn_invFunOn
  refine ⟨ho,image_open ho hf hi,hf,?_,mapsTo_image _ _,?_,he,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact analytic_inverse ho hf hi he hx
  · rintro _ ⟨x,hx,rfl⟩
    rwa [he hx]
  · rintro _ ⟨x,hx,rfl⟩
    rw [he hx]

/-- The normalized form on a proper simply connected open subset of ℂ. -/
theorem riemann_mapping_at (ho : IsOpen U) (hs : IsSimplyConnected U)
    (ht : U ≠ univ) (ha : a ∈ U) :
    ∃ f g : ℂ → ℂ,Biholomorphic f g U (ball 0 1) ∧ f a = 0 := by
  obtain ⟨b,hb,hne⟩ := (((ho.eventually_mem ha).filter_mono
    (nhdsWithin_le_nhds (s:={a}ᶜ))).and eventually_mem_nhdsWithin).exists
  obtain ⟨k,hk⟩ := start ho hs ht ha
  obtain ⟨f,hf,hm⟩ := extremal ho hs.isPathConnected.isConnected.isPreconnected ha hb hne hk
  have h := biholomorphic ho hf.analytic hf.inj
  rw [maximal_onto ho hs ha hb hne hf hm] at h
  exact ⟨f,_,h,hf.zero⟩

theorem riemann_mapping (ho : IsOpen U) (hs : IsSimplyConnected U) (ht : U ≠ univ) :
    ∃ f g : ℂ → ℂ,Biholomorphic f g U (ball 0 1) := by
  obtain ⟨a,ha⟩ := hs.nonempty
  obtain ⟨f,g,h,_⟩ := riemann_mapping_at ho hs ht ha
  exact ⟨f,g,h⟩

end ANNS.ChapterIII.Uniformization
