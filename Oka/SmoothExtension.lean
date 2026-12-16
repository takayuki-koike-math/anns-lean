module

public import Oka.DenseCriteria
public import Oka.Removable
public import Oka.TracePairing

/-! Use local holomorphic retractions to extend from a dense complement to the regular locus. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable {S T Z : Set V} {p : V} {f g : V → ℂ} {I : Type} [Fintype I]

/-- Smoothness in the local holomorphic retract formulation. -/
def smooth (Z : Set V) : Set V := {x | x ∈ Z ∧ ∃ ρ : V → V, AnalyticAt ℂ ρ x ∧
  ∀ᶠ z in 𝓝 x, ρ z ∈ Z ∧ (z ∈ Z → ρ z = z)}

theorem smooth_near [FiniteDimensional ℂ V] (hp : p ∈ smooth Z) :
    ∀ᶠ x in 𝓝 p, x ∈ Z → x ∈ smooth Z := by
  obtain ⟨_,ρ,hρ,he⟩ := hp
  filter_upwards [hρ.eventually_analyticAt,he.eventually_nhds] with x hx he' hz
  exact ⟨hz,ρ,hx,he'⟩

theorem smooth_congr (e : ∀ᶠ z in 𝓝 p, z ∈ Z ↔ z ∈ T) (h : p ∈ smooth Z) :
    p ∈ smooth T := by
  obtain ⟨hp,ρ,hρ,he⟩ := h
  have ht := hρ.continuousAt.tendsto
  rw [he.self_of_nhds.2 hp] at ht
  refine ⟨e.self_of_nhds.mp hp,ρ,hρ,?_⟩
  filter_upwards [he,e,ht.eventually e] with z hz hz' hw
  exact ⟨hw.mp hz.1,fun h => hz.2 (hz'.mpr h)⟩

structure DensePart (S Z : Set V) (p : V) : Prop where
  sub : ∀ᶠ z in 𝓝 p, z ∈ S → z ∈ smooth Z
  dense : DenseAlong S Z p
  exceptional : AnalyticSetAt (Z \ S) p

theorem analytic_near (h : AnalyticSetAt Z p) : ∀ᶠ q in 𝓝 p, AnalyticSetAt Z q := by
  obtain ⟨m,F,hF,he⟩ := h
  filter_upwards [Filter.eventually_all.mpr (fun i => (hF i).eventually_analyticAt),
    he.eventually_nhds] with q hq hqe using ⟨m,F,hq,hqe⟩

theorem DensePart.near (h : DensePart S Z p) : ∀ᶠ q in 𝓝 p, DensePart S Z q := by
  filter_upwards [h.sub.eventually_nhds,h.dense.eventually_nhds,analytic_near h.exceptional]
    with q hs hd he using ⟨hs,hd,he⟩

variable [FiniteDimensional ℂ V]

theorem DensePart.extend_smooth (h : DensePart S Z p) (hp : p ∈ smooth Z) (hf : WeakGerm S p f) :
    ∃ F : V → ℂ, AnalyticAt ℂ F p ∧ ∀ᶠ z in 𝓝 p, z ∈ S → F z = f z := by
  obtain ⟨hp,ρ,hρ,he⟩ := hp
  have hfix := he.self_of_nhds.2 hp
  have ht := hρ.continuousAt.tendsto
  rw [hfix] at ht
  obtain ⟨m,g,hg,heq⟩ := h.exceptional
  have hi : ∃ i, ∃ᶠ z in 𝓝 p, z ∈ S ∧ g i z ≠ 0 := by
    by_contra! h'
    apply h.dense.self_of_nhds hp
    filter_upwards [heq,h.sub,Filter.eventually_all.mpr h'] with z hz hzs hzi hs
    exact (hz.mpr (fun i => hzi i hs)).2 hs
  obtain ⟨i,hi⟩ := hi
  let d := g i ∘ ρ
  have hd : AnalyticAt ℂ d p := (hg i).comp_of_eq hρ hfix
  have hn : ∃ᶠ z in 𝓝 p, d z ≠ 0 := by
    intro e
    apply hi
    filter_upwards [e,h.sub,he] with z hz hz' he' hs
    exact hz (by simpa only [d,Function.comp_apply,he'.2 (hz' hs.1).1] using hs.2)
  obtain ⟨M,hM,hf⟩ := hf
  have hv : ∀ᶠ z in 𝓝 p, d z ≠ 0 → ρ z ∈ S := by
    filter_upwards [he,ht.eventually heq] with z hz hz' hn
    by_contra hns
    exact hn ((hz'.mp ⟨hz.1,hns⟩) i)
  have hrf : ∀ᶠ z in 𝓝 p, ρ z ∈ S → AnalyticAt ℂ (f ∘ ρ) z ∧ ‖(f ∘ ρ) z‖ ≤ M := by
    filter_upwards [ht.eventually hf,hρ.eventually_analyticAt,he.eventually_nhds,
      ht.eventually heq,ht.eventually (Filter.eventually_all.mpr
        (fun i => (hg i).eventually_analyticAt)),ht.eventually heq.eventually_nhds]
      with z hz ha hr he' hg' he'' hs
    obtain ⟨⟨u,hu,hue⟩,hb⟩ := hz hs
    refine ⟨(hu.comp ha).congr ?_,hb⟩
    obtain ⟨j,hj⟩ := not_forall.mp (fun h => (he'.mpr h).2 hs)
    have tt := ha.continuousAt.tendsto
    filter_upwards [tt.eventually hue,hr,tt.eventually he'',
      tt.eventually ((hg' j).continuousAt.eventually_ne hj)] with w hw hw' ew hne
    apply hw
    by_contra hn
    exact hne ((ew.mp ⟨hw'.1,hn⟩) j)
  obtain ⟨F,hF,hfe⟩ := Extension.riemann (f := f ∘ ρ) (M := M) hd (by
    filter_upwards [hv,hrf] with z hz hh hne using hh (hz hne))
  refine ⟨F,hF,?_⟩
  filter_upwards [hF.eventually_analyticAt,hrf,h.sub,he,Weak.dense_near hd hn,
    hfe.eventually_nhds] with z hza hzr hzs he' hzd hze hs
  have hfix' := he'.2 (hzs hs).1
  have e := dense_value (S := {z | d z ≠ 0}) hzd hza.continuousAt
    (hzr (hfix'.symm ▸ hs)).1.continuousAt hze
  simpa only [Function.comp_apply,hfix'] using e

/-- Local extensions agree at every regular point because S is dense there.
The same bound as on S holds on the entire regular locus. -/
theorem DensePart.extend (h : DensePart S Z p) (hf : WeakGerm S p f) :
    ∃ F, WeakGerm (smooth Z) p F ∧ ∀ᶠ z in 𝓝 p, z ∈ S → F z = f z := by
  let A := fun q => q ∈ smooth Z ∧ DensePart S Z q ∧ WeakGerm S q f
  choose! g hg he using fun q (hq : A q) => hq.2.1.extend_smooth hq.1 hq.2.2
  let F := fun q => g q q
  have hfnear := hf.near
  obtain ⟨M,hm,hM⟩ := hf
  refine ⟨F,⟨M,hm,?_⟩,?_⟩
  · filter_upwards [h.near.eventually_nhds,hfnear.eventually_nhds,
      hM.eventually_nhds] with q hq hqf hqm hqs
    have ha : A q := ⟨hqs,hq.self_of_nhds,hqf.self_of_nhds⟩
    refine ⟨⟨g q,hg q ha,?_⟩,?_⟩
    · filter_upwards [hq,hqf,(hg q ha).eventually_analyticAt,(he q ha).eventually_nhds]
        with z hz hzf hga hge hzs
      have ha' : A z := ⟨hzs,hz,hzf⟩
      apply dense_value (hz.dense.self_of_nhds hzs.1) hga.continuousAt (hg z ha').continuousAt
      filter_upwards [hge, he z ha'] with w hw hw' hs using (hw hs).trans (hw' hs).symm
    · by_contra! hne
      apply ha.2.1.dense.self_of_nhds hqs.1
      filter_upwards [(hg q ha).continuousAt.norm.eventually_const_lt hne,hqm,he q ha]
        with w hw hw' hew hs
      exact (hw.not_ge (by rw [hew hs]; exact (hw' hs).2))
  · filter_upwards [h.sub,h.near,hfnear] with z hz h' hf' hs
    exact (he z ⟨hz hs,h',hf'⟩).self_of_nhds hs

theorem DensePart.transfer (h : DensePart S Z p) (hc : CoherentAt S p) :
    CoherentAt (smooth Z) p := by
  have hd : DenseAlong S (smooth Z) p := by
    filter_upwards [h.dense] with q hq hs using hq hs.1
  exact ⟨dense_uniform hd h.sub hc.1 (fun _ => h.extend),dense_relations hd h.sub hc.2⟩

end Oka.Third
