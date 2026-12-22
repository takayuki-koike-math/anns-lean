module

public import ANNS.ChapterIII.PerezMovingComposition

/-! # ANNS III.3.23(ii). An outside annulus independent of the index -/

@[expose] public section
noncomputable section

open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {h e : OpenPartialHomeomorph ℂ ℂ} {U W S : Set ℂ}

/-- Invariance keeps the transported points in the exterior. -/
private theorem analytic_transport (hh : ExteriorHolomorphic U h)
    (he : U ⊆ e.source) (he' : e '' U = U)
    (hw : W ⊆ e.source) (ha : AnalyticOnNhd ℂ e W)
    (hs : S ⊆ {z : ℂ | 1 < ‖z‖}) (hm : MapsTo h S W) :
    MapsTo (e ∘ h) S h.target ∧ AnalyticOnNhd ℂ (fun z => h.symm (e (h z))) S ∧
    ∀ z ∈ S, 1 < ‖h.symm (e (h z))‖ := by
  have ht : MapsTo (e ∘ h) S h.target := by
    intro z hz
    rw [hh.target]
    intro hu
    rw [← he'] at hu
    obtain ⟨y,hy,hye⟩ := hu
    exact hh.toExterior.avoids (hs hz) (e.injOn (he hy) (hw (hm hz)) hye ▸ hy)
  refine ⟨ht,fun z hz => ?_,fun z hz => ?_⟩
  · have ha' : AnalyticAt ℂ h.symm (e (h z)) := hh.inverse _ (ht hz)
    exact (ha'.comp (ha _ (hm hz))).comp (hh.regular z (hh.toExterior.source_iff.mpr (hs hz)))
  · exact hh.toExterior.source_iff.mp (h.map_target (ht hz))

/-- The first, one-sided step of III.3.23(ii). This does not assert convergence
on the unit circle or on its inside. -/
theorem common_outer_composition
    {K : ℕ → Set ℂ} {V : Set ℂ} {H f : OpenPartialHomeomorph ℂ ℂ}
    {A F : ℕ → OpenPartialHomeomorph ℂ ℂ} {M : ℝ}
    (hh : ∀ i, ExteriorHolomorphic (K i) (A i))
    (hk : ∀ i, (0 : ℂ) ∈ K i) (hr : 0 < M) (hs : ∀ i, K i ⊆ ball 0 M)
    (hH : ExteriorHolomorphic V H)
    (ht : TendstoLocallyUniformlyOn (fun i z => A i z) H atTop {z : ℂ | 1 < ‖z‖})
    (hi : TendstoLocallyUniformlyOn (fun i y => (A i).symm y) H.symm atTop H.target)
    (ho : IsOpen W) (hv : V ⊆ W) (hw : W ⊆ f.source) (hf : AnalyticOnNhd ℂ f W)
    (he : f '' V = V)
    (hl : ∀ᶠ i in atTop, K i ⊆ W ∧ W ⊆ (F i).source ∧
      AnalyticOnNhd ℂ (F i) W ∧ F i '' K i = K i)
    (hc : TendstoLocallyUniformlyOn (fun i z => F i z) f atTop W) :
    ∃ r : ℝ, 1 < r ∧
      let D := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < r}
      (AnalyticOnNhd ℂ (fun z => H.symm (f (H z))) D ∧
        ∀ z ∈ D, 1 < ‖H.symm (f (H z))‖) ∧
      (∀ᶠ i in atTop, AnalyticOnNhd ℂ (fun z => (A i).symm (F i (A i z))) D ∧
        ∀ z ∈ D, 1 < ‖(A i).symm (F i (A i z))‖) ∧
      TendstoLocallyUniformlyOn (fun i z => (A i).symm (F i (A i z)))
        (fun z => H.symm (f (H z))) atTop D := by
  obtain ⟨s,hs',hb⟩ := uniform_outer_collar hh hk hr hs hH hi ho hv
  obtain ⟨t,ht',hd⟩ := hH.toExterior.outer_collar ho hv
  let D := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < min s t}
  have hsub : D ⊆ {z : ℂ | 1 < ‖z‖} := fun _ hz => hz.1
  have hm : MapsTo H D W := fun z hz => hd z hz.1 (lt_min_iff.mp hz.2).2
  obtain ⟨hmf,hext⟩ := analytic_transport hH (hv.trans hw) he hw hf hsub hm
  refine ⟨min s t,lt_min hs' ht',hext,?_,?_⟩
  · filter_upwards [hl,hb] with i hli hbi
    obtain ⟨h1,h2,h3,h4⟩ := hli
    have hmi : MapsTo (A i) D W := fun z hz => hbi z hz.1 (lt_min_iff.mp hz.2).1
    exact (analytic_transport (hh i) (h1.trans h2) h4 h2 h3 hsub hmi).2
  · have cH : ContinuousOn H D :=
      H.continuousOn.mono (fun _ hz => hH.toExterior.source_iff.mpr (hsub hz))
    have cf := f.continuousOn.mono hw
    have hf' := moving_composition (ht.mono hsub) hc cH cf ho hm
    exact moving_composition hf' hi (cf.comp cH hm) H.continuousOn_symm H.open_target hmf

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
