module

public import Oka.WeakGerm

/-! Pass generation and relations from a dense open part to a larger regular set. -/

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

def DenseAlong (S T : Set V) (p : V) :=
  ∀ᶠ q in 𝓝 p, q ∈ T → ∃ᶠ z in 𝓝 q, z ∈ S

omit [NormedSpace ℂ V] in
theorem dense_value (hp : ∃ᶠ z in 𝓝 p, z ∈ S) (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (he : ∀ᶠ z in 𝓝 p, z ∈ S → f z = g z) : f p = g p := by
  by_contra hn
  apply hp
  filter_upwards [he, (hf.sub hg).eventually_ne (sub_ne_zero.mpr hn)] with z hz hne hs
  exact hne (sub_eq_zero.mpr (hz hs))

theorem dense_agree (hp : ∃ᶠ z in 𝓝 p, z ∈ S)
    (hs : ∀ᶠ z in 𝓝 p, z ∈ S → z ∈ T) (ht : p ∈ T) (hf : Regular T f p) (hg : Regular T g p)
    (he : ∀ᶠ z in 𝓝 p, z ∈ S → f z = g z) : f p = g p := by
  obtain ⟨u,hu,hue⟩ := hf
  obtain ⟨v,hv,hve⟩ := hg
  rw [← hue.self_of_nhds ht,← hve.self_of_nhds ht]
  apply dense_value hp hu.continuousAt hv.continuousAt
  filter_upwards [he,hue,hve,hs] with z hz hzu hzv hzs hz'
  rw [hzu (hzs hz'),hzv (hzs hz'),hz hz']

theorem dense_zero (hd : DenseAlong S T p) (hs : ∀ᶠ z in 𝓝 p, z ∈ S → z ∈ T)
    (hf : WeakGerm T p f) (he : ∀ᶠ z in 𝓝 p, z ∈ S → f z = 0) :
    ∀ᶠ z in 𝓝 p, z ∈ T → f z = 0 := by
  filter_upwards [hd,hs.eventually_nhds,hf.near,he.eventually_nhds] with q hq hqs hqf hqe hqt
  exact dense_agree (g := fun _ => 0) (hq hqt) hqs hqt (hqf.reg hqt)
    ⟨fun _ => 0,analyticAt_const,Eventually.of_forall fun _ _ => rfl⟩ hqe

theorem dense_relations (hd : DenseAlong S T p) (hs : ∀ᶠ z in 𝓝 p, z ∈ S → z ∈ T)
    (h : Relations S p) : Relations T p := by
  intro I _ F hF B hB
  obtain ⟨m,G,hG,hGe,hgen⟩ := h F (fun i => (hF i).restrict hs) B hB
  refine ⟨m,G,hG,?_,?_⟩
  · filter_upwards [hd,hs.eventually_nhds,hGe.eventually_nhds,
      Filter.eventually_all.mpr (fun i => (hF i).near),
      Filter.eventually_all.mpr (fun j => Filter.eventually_all.mpr
        (fun i => (hG j i).eventually_analyticAt))] with q hq hqs hqe hqF hqG v
    refine ⟨(hqe.self_of_nhds v).1,fun hqt => ?_⟩
    let g := fun z => ∑ i, F i z * combine G z v i
    have hg : WeakGerm T q g := by
      apply weak_sum _ (fun i z => F i z * combine G z v i)
      exact fun i => (hqF i).mul (weak_of_analytic _ (analytic_sum _
        (fun j x => v j * G j i x) (fun j _ => analyticAt_const.mul (hqG j i))))
    exact dense_agree (f := g) (g := fun _ => 0) (hq hqt) hqs hqt (hg.reg hqt)
      ⟨fun _ => 0,analyticAt_const,Eventually.of_forall fun _ _ => rfl⟩
      (hqe.mono (fun _ hz => (hz v).2))
  · filter_upwards [hgen,hs.eventually_nhds] with q hq hqs f hf he
    apply hq f hf
    filter_upwards [he,hqs] with x hx hxs using ⟨hx.1,fun hs => hx.2 (hxs hs)⟩

theorem dense_uniform (hd : DenseAlong S T p) (hs : ∀ᶠ z in 𝓝 p, z ∈ S → z ∈ T)
    (h : Uniform S p) (he : ∀ f, WeakGerm S p f → ∃ F, WeakGerm T p F ∧
      ∀ᶠ z in 𝓝 p, z ∈ S → F z = f z) : Uniform T p := by
  obtain ⟨I,fi,G,hG,hgen⟩ := h
  choose H hH hHe using fun i => he _ (hG i)
  refine ⟨I,fi,H,hH,?_⟩
  filter_upwards [hd.eventually_nhds, hs.eventually_nhds,hgen,
    Filter.eventually_all.mpr (fun i => (hH i).near),
    (Filter.eventually_all.mpr hHe).eventually_nhds] with q hqd hqs hq hqH hqe f hf
  obtain ⟨a,ha,hae⟩ := hq f (hf.restrict hqs)
  let g := fun z => ∑ i, a i z * H i z
  have hg : WeakGerm T q g := weak_sum _ (fun i => a i * H i)
    (fun i => (weak_of_analytic T (ha i)).mul (hqH i))
  refine ⟨a,ha,?_⟩
  filter_upwards [hqd,hqs.eventually_nhds,hf.near,hg.near,hae.eventually_nhds,
    hqe.eventually_nhds] with z hzd hzs hzf hzg hza hze hzt
  apply dense_agree (g := g) (hzd hzt) hzs hzt (hzf.reg hzt) (hzg.reg hzt)
  filter_upwards [hza,hze] with x hxa hxe hxs
  rw [hxa hxs]
  exact Finset.sum_congr rfl (fun i _ => congrArg (a i x * ·) (hxe i hxs).symm)

end Oka.Third
