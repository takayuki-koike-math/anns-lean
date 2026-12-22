module

public import ANNSUedaBridge.PerezCommonContinuity
public import ANNSUedaBridge.PerezLimitChart
public import ANNS.ChapterIII.PerezContactData

/-! # ANNS III.3.23–24. Passing exterior rotation numbers to a filled limit -/

@[expose] public section
noncomputable section
open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez

open ExteriorHolomorphic

variable {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    {A F : ℕ → OpenPartialHomeomorph ℂ ℂ} {H f : OpenPartialHomeomorph ℂ ℂ}
    {d M : ℝ} {W V : Set ℂ}

/-- A single subsequence suffices when the charts were not normalized.
Both the angle and the compactum in the conclusion are the specified limits. -/
theorem external_angle_limit
    {β : ℕ → ℝ} {θ : ℝ}
    (ht : Tendsto K atTop (𝓝 L))
    (hk : ∀ i, (0 : ℂ) ∈ K i) (hs : ∀ i, (K i : Set ℂ) ⊆ closedBall 0 M)
    (hd : 0 < d) (hb : ∀ i, d ≤ Metric.diam (K i : Set ℂ))
    (hβ : Tendsto β atTop (𝓝 θ))
    (ha : ∀ i, ExternalAngle (F i) (K i) (β i))
    (hL : SiegelCompactum f (fill L))
    (ho : IsOpen W) (hv : fill L ⊆ W) (hw : W ⊆ f.source) (hf : AnalyticOnNhd ℂ f W)
    (hl : ∀ i, (K i : Set ℂ) ⊆ W ∧ W ⊆ (F i).source ∧
      AnalyticOnNhd ℂ (F i) W ∧ F i '' (K i : Set ℂ) = (K i : Set ℂ))
    (hc : TendstoLocallyUniformlyOn (fun i z => F i z) f atTop W) :
    ExternalAngle f (fill L) θ := by
  have h (i : ℕ) : ∃ (a : OpenPartialHomeomorph ℂ ℂ) (p : CirclePair),
      ExteriorHolomorphic (K i) a ∧ p.Represents (F i) a ∧
      p.number = (β i : AddCircle (1:ℝ)) := by
    obtain ⟨a,g,G,I,r,hg,e,t,b,c,u,v⟩ := ha i
    exact ⟨a,⟨g,hg,G,I,b,c⟩,e,⟨r,t,u⟩,v⟩
  choose A P a b c using h
  obtain ⟨σ,H,hσ,e,x,y⟩ := exterior_chart_limit ht a hk hs hd hb
  obtain ⟨p,hp⟩ := CirclePair.of_exterior e hL.compact hL.connected.nonempty
    ho hv hw hf hL.invariant
  have hc' : TendstoLocallyUniformlyOn (fun i z => F (σ i) z) f atTop W := by
    intro u hu z hz
    obtain ⟨s,a,b⟩ := hc u hu z hz
    exact ⟨s,a,hσ.tendsto_atTop.eventually b⟩
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := common_annulus_of_charts
    (K := K ∘ σ) (F := F ∘ σ) (A := A ∘ σ) (P := P ∘ σ)
    (fun i => a (σ i)) (fun i => hk (σ i)) (fun i => hs (σ i)) e x y
    ho hv hw hf hL.invariant (Eventually.of_forall fun i => hl (σ i))
    hc' hp (Eventually.of_forall fun i => b (σ i))
  have hn : Tendsto (fun i => (β (σ i) : AddCircle (1:ℝ))) atTop (𝓝 (θ : AddCircle (1:ℝ))) :=
    ((AddCircle.continuous_mk' (1:ℝ)).tendsto θ).comp (hβ.comp hσ.tendsto_atTop)
  obtain ⟨r,hr,hr'⟩ := hp
  exact ⟨H,p.map,p.direct,p.inverse,r,p.positive,e,hr,p.front,p.back,hr',
    tendsto_nhds_unique he (hn.congr' (Eventually.of_forall fun i => (c (σ i)).symm))⟩

end ANNS.ChapterIII.Dynamics.Perez
