module

public import ANNS.ChapterIII.WeierstrassTrackedModel

/-! # Comparing two unrelated coordinate embeddings on their common compact subset -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge WeierstrassLift

variable {X E F : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : X → Chart X} {n : ℕ} {x : X} {f : X → E} {g : X → F} {K : Set X}

theorem Recovered.pair (h : Recovered C f x) (h' : Recovered C g x) (hx : x ∈ (C x).e.source) :
    Recovered C (fun u => (f u,g u)) x := by
  obtain ⟨q,hq,hc,ha,he,hr⟩ := h
  obtain ⟨r,hq',hc',ha',he',hr'⟩ := h'
  let p := (f x,g x)
  let e := (C x).e
  have h1 := (ContinuousLinearMap.fst ℝ E F).analyticAt p
  have h2 := (ContinuousLinearMap.snd ℝ E F).analyticAt p
  have h3 : AnalyticAt ℝ (e ∘ (q ∘ Prod.fst)) p := ha.comp_of_eq h1 rfl
  have h4 : AnalyticAt ℝ (e ∘ (r ∘ Prod.snd)) p := ha'.comp_of_eq h2 rfl
  have ht : ∀ᶠ y in 𝓝 p, ∀ u : X, f u = y.1 → q y.1 = u :=
    h1.continuousAt.eventually he
  refine ⟨q ∘ Prod.fst,hq,hc.comp_of_eq h1.continuousAt rfl,h3,
    ht.mono (fun _ h u he => h u (congrArg Prod.fst he)),?_⟩
  have hf : Rule p (fun y z => y.1 = f (q y.1) ↔ z.1 = f (q z.1)) :=
    Rule.comp (P := fun y z => y = f (q y) ↔ z = f (q z)) h1 hr
  have hg : Rule p (fun y z => y.2 = g (r y.2) ↔ z.2 = g (r z.2)) :=
    Rule.comp (P := fun y z => y = g (r y) ↔ z = g (r z)) h2 hr'
  let N := {y : E × F | q y.1 ∈ e.source ∧ r y.2 ∈ e.source ∧
    ∀ u, g u = y.2 → r y.2 = u}
  have hn : N ∈ 𝓝 p := by
    have hm : q ⁻¹' e.source ∈ 𝓝 (f x) := hc.preimage_mem_nhds (e.open_source.mem_nhds (by rwa [hq]))
    have hm' : r ⁻¹' e.source ∈ 𝓝 (g x) := hc'.preimage_mem_nhds (e.open_source.mem_nhds (by rwa [hq']))
    filter_upwards [h1.continuousAt.preimage_mem_nhds hm,
      h2.continuousAt.preimage_mem_nhds hm',h2.continuousAt.eventually he'] with y hy hz ht'
    exact ⟨hy,hz,ht'⟩
  have describe (y : E × F) (hy : y ∈ N) :
      y = (f (q y.1),g (q y.1)) ↔
      y.1 = f (q y.1) ∧ y.2 = g (r y.2) ∧ e (q y.1) = e (r y.2) := by
    constructor
    · intro h
      have hi : r y.2 = q y.1 := hy.2.2 _ (congrArg Prod.snd h.symm)
      exact ⟨congrArg Prod.fst h,by rw [hi]; exact congrArg Prod.snd h,congrArg e hi.symm⟩
    rintro ⟨hu,hv,hv'⟩
    exact Prod.ext hu (hv.trans (congrArg g (e.injOn hy.1 hy.2.1 hv').symm))
  refine (hf.and (hg.and (equal_rule h3 h4))).near hn ?_
  intro y hy z hz h
  exact (describe y hy).trans ((and_congr h.1 (and_congr h.2.1 h.2.2)).trans (describe z hz).symm)

theorem recovered_presentation (ha : RealAtlas C n) (hk : IsCompact K) (hs : Semianalytic C K)
    (hf : Continuous f) (hr : ∀ x ∈ K, Recovered C f x) :
    Presented (f ∘ (Subtype.val : K → X)) := by
  let _ := isCompact_iff_compactSpace.mp hk
  let j := f ∘ (Subtype.val : K → X)
  have hi : Function.Injective j := fun x _ h => Subtype.ext ((hr _ x.property).injective h)
  have he : IsEmbedding j := ((hf.comp continuous_subtypeVal).isClosedEmbedding hi).isEmbedding
  apply Presented.basic he
  intro u
  have eq : range j = f '' K := by
    ext y
    exact ⟨fun ⟨x,h⟩ => ⟨_,x.property,h⟩,fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩⟩
  rw [eq]
  exact ((hr _ u.property).push (ha.2.1 _) (hs.chart_rule ha _) (hs.chart_rule ha _)).imp
    (fun _ _ h => h.1)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
