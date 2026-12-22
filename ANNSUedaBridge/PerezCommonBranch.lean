module

public import ANNS.ChapterIII.PerezCommonComposition
public import ANNSUedaBridge.ExteriorBranch

/-! # ANNS III.3.23(ii). Univalence on a common exterior annulus -/

@[expose] public section
noncomputable section
open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {W : Set ℂ}

/-- Transport through exterior coordinates preserves injectivity wherever
the original map is defined and the invariant set is in its source. -/
theorem transport_injective {K S : Set ℂ} {h f : OpenPartialHomeomorph ℂ ℂ}
    (hh : Exterior K h) (hK : K ⊆ f.source) (he : f '' K = K)
    (hs : S ⊆ {z : ℂ | 1 < ‖z‖}) (hm : MapsTo h S f.source) :
    InjOn (CircleKAM.exteriorMap f h) S := by
  have ht (z : ℂ) (hz : z ∈ S) : f (h z) ∈ h.target := by
    rw [hh.target]
    intro hu
    rw [← he] at hu
    obtain ⟨y,hy,hye⟩ := hu
    exact hh.avoids (hs hz) (f.injOn (hK hy) (hm hz) hye ▸ hy)
  intro z hz w hw e
  exact h.injOn (hh.source_iff.mpr (hs hz)) (hh.source_iff.mpr (hs hw))
    (f.injOn (hm hz) (hm hw) (h.symm.injOn (ht z hz) (ht w hw) e))

/-- Under the hypotheses of the common exterior convergence result, the
transports are univalent on one fixed annulus, including the limit map. -/
theorem common_outer_branches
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
    ∃ r : ℝ, 1 < r ∧ CircleKAM.OuterBranch (CircleKAM.exteriorMap f H) r ∧
      (∀ᶠ i in atTop, CircleKAM.OuterBranch (CircleKAM.exteriorMap (F i) (A i)) r) ∧
      TendstoLocallyUniformlyOn (fun i => CircleKAM.exteriorMap (F i) (A i))
        (CircleKAM.exteriorMap f H) atTop {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < r} := by
  obtain ⟨r,pr,a,b,c⟩ := common_outer_composition hh hk hr hs hH ht hi ho hv hw hf he hl hc
  obtain ⟨s,ps,bs⟩ := uniform_outer_collar hh hk hr hs hH hi ho hv
  obtain ⟨t,pt,bt⟩ := hH.toExterior.outer_collar ho hv
  let u := min r (min s t)
  let D := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < u}
  have pu : 1 < u := lt_min pr (lt_min ps pt)
  have sub : D ⊆ {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < r} :=
    fun _ hz => ⟨hz.1, (lt_min_iff.mp hz.2).1⟩
  have ext : D ⊆ {z : ℂ | 1 < ‖z‖} := fun _ hz => hz.1
  refine ⟨u, pu, ⟨pu, a.1.mono sub, fun z hz => a.2 z (sub hz), ?_⟩, ?_, c.mono sub⟩
  · apply transport_injective hH.toExterior (hv.trans hw) he ext
    exact fun z hz => hw (bt z hz.1 (lt_min_iff.mp (lt_min_iff.mp hz.2).2).2)
  · filter_upwards [hl, b, bs] with i li bi si
    obtain ⟨hiK, hiW, _, hiE⟩ := li
    refine ⟨pu, bi.1.mono sub, fun z hz => bi.2 z (sub hz), ?_⟩
    apply transport_injective (hh i).toExterior (hiK.trans hiW) hiE ext
    exact fun z hz => hiW (si z hz.1 (lt_min_iff.mp (lt_min_iff.mp hz.2).2).1)

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
