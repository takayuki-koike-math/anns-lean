module

public import Oka.Graph

/-! Move the analytic image, sections and relations on the graph back to the original source. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second Metric HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

variable {π : V → B} {Z : Set V} {p : B} {a : V}

def GeneratesAt (π : V → B) (Z : Set V) (p : B) {I : Type} [Fintype I]
    (G : I → V → ℂ) : Prop :=
  ∀ᶠ q in 𝓝 p, ∀ f : V → ℂ, (∀ z ∈ Points π Z q, Regular Z f z) →
    ∃ c : I → B → ℂ, (∀ i, AnalyticAt ℂ (c i) q) ∧
      ∀ z ∈ Points π Z q, ∀ᶠ w in 𝓝 z, w ∈ Z → f w = ∑ i, c i (π w) * G i w

theorem embed_analytic (p : B) (a : V) {z} (h : AnalyticAt ℂ π z) :
    AnalyticAt ℂ (embed π p a) z :=
  (h.sub analyticAt_const).prod (analyticAt_id.sub analyticAt_const)

omit [NormedSpace ℂ B] in
theorem to_origin (p : B) : Tendsto (fun x => x - p) (𝓝 p) (𝓝 0) := by
  simpa using (show Continuous (fun x : B => x-p) from continuous_id.sub continuous_const).tendsto p

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]

theorem local_image (hs : Concentrated π Z p a) (ha : π a = p)
    (hZ : AnalyticSetAt Z a) (hf : AnalyticAt ℂ π a) :
    AnalyticSetAt (π '' Z) p := by
  have h := works_fst.image (graph_analytic hZ hf) (graph_shrinks hs hf ha)
  have e : π '' Z = (fun x => x - p) ⁻¹' (Prod.fst '' Graph π Z p a) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨embed π p a z,embed_mem hz p a,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨hz,hπ⟩,hu⟩
      change u = x-p at hu
      exact ⟨v+a,hz,hπ.trans (by simp [hu])⟩
  rw [e]
  exact AnalyticSetAt.pullback _ (analyticAt_id.sub analyticAt_const) (by simpa)

theorem local_relations (hs : Concentrated π Z p a) (ha : π a = p)
    (hZ : AnalyticSetAt Z a) (hf : AnalyticAt ℂ π a)
    {I : Type} [Fintype I] (f : I → V → ℂ) (hr : ∀ i, Regular Z (f i) a) :
    Restricts p (Along π Z (LinearTest f)) := by
  choose g hg he using hr
  have h := works_fst.rel (graph_analytic hZ hf) (graph_shrinks hs hf ha)
    (fun i z => g i (z.2+a)) (fun i => (hg i).comp_of_eq (analyticAt_snd.add analyticAt_const)
      (zero_add a))
  have h' : Restricts p (Along π Z (LinearTest g)) := by
    apply restrict_shift
    apply h.congr
    intro x v
    constructor
    · intro hv z hz hzx
      have hh := hv _ (embed_mem hz p a) (show (embed π p a z).1 = x by simp [embed,hzx])
      simpa only [LinearTest,embed,sub_add_cancel] using hh
    · rintro hv ⟨x,y⟩ ⟨hz,hπ⟩ rfl
      exact hv (y+a) hz hπ
  apply restrict_congr h'
  filter_upwards [hs (Filter.eventually_all.mpr he)] with x hx v
  have hfg (z) (hz : z ∈ Z) (hπ : π z = x) :
      LinearTest f z v ↔ LinearTest g z v := by
    have e (i) := hx z ⟨hz,hπ⟩ i hz
    simp only [LinearTest,e]
  exact ⟨fun h z hz hπ => (hfg z hz hπ).mpr (h z hz hπ),
    fun h z hz hπ => (hfg z hz hπ).mp (h z hz hπ)⟩

theorem local_sections (hs : Concentrated π Z p a) (ha : π a = p)
    (hZ : AnalyticSetAt Z a) (hf : AnalyticAt ℂ π a) :
    ∃ (n : ℕ) (G : Fin n → V → ℂ), (∀ i, AnalyticAt ℂ (G i) a) ∧ GeneratesAt π Z p G := by
  obtain ⟨n,G,hG,he⟩ := works_fst.spans (graph_analytic hZ hf) (graph_shrinks hs hf ha)
  refine ⟨n,fun i => G i ∘ embed π p a,fun i => (hG i _).comp (embed_analytic p a hf),?_⟩
  filter_upwards [(to_origin p).eventually he, hs hf.eventually_analyticAt] with q hq hc f hr
  choose! g hg hge using (show ∀ z ∈ Points π Z q,
    ∃ g : V → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝 z, w ∈ Z → g w = f w from hr)
  obtain ⟨c,hc',hce⟩ := hq (fun z w => g (z.2+a) (w.2+a)) (by
    intro z hz hqz
    have hm : z.2+a ∈ Points π Z q := ⟨hz.1,hz.2.trans (by rw [hqz, sub_add_cancel])⟩
    exact (hg _ hm).comp_of_eq (analyticAt_snd.add analyticAt_const) rfl)
  refine ⟨fun i x => c i (x-p), fun i => (hc' i).comp_of_eq
    (analyticAt_id.sub analyticAt_const) rfl, ?_⟩
  intro z hz
  have h := hce (embed π p a z) (embed_mem hz.1 p a) (by simp [embed,hz.2])
  have ht := (embed_analytic p a (hc z hz)).continuousAt.tendsto
  filter_upwards [ht.eventually h,hge z hz] with w hw hgw hwz
  rw [← hgw hwz]
  simpa only [embed,sub_add_cancel,Function.comp_apply] using hw (embed_mem hwz p a)

end Oka.FiniteMap
