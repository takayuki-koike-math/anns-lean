module

public import Oka.ChartMaps
public import Oka.MonicCoherence

/-! Transfer generators and the common denominator from the primitive hypersurface to the analytic set. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}
open HolGerm Weak
variable {t : V → ℂ} {n : ℕ} {c : Fin (n+1) → B → ℂ}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]
variable {d : B → ℂ} {J : B × ℂ → V}

omit [FiniteDimensional ℂ V] in
theorem weak_comp {U : Set B} {b : B} {g : B → ℂ}
    (hp : π a = b) (hπ : AnalyticAt ℂ π a)
    (hs : ∀ᶠ z in 𝓝 a, z ∈ S → π z ∈ U) (hf : WeakGerm U b g) :
    WeakGerm S a (g ∘ π) := by
  subst b
  obtain ⟨M,hm,hf⟩ := hf
  refine ⟨M,hm,?_⟩
  filter_upwards [hπ.eventually_analyticAt,hπ.continuousAt.tendsto.eventually hf,hs.eventually_nhds]
    with z hz hh hs' hzs
  obtain ⟨⟨b,hb,hbe⟩,hk⟩ := hh (hs'.self_of_nhds hzs)
  refine ⟨⟨b ∘ π,hb.comp hz,?_⟩,hk⟩
  filter_upwards [hz.continuousAt.tendsto.eventually hbe,hs'] with w hw hw' hws using hw (hw' hws)

omit [FiniteDimensional ℂ V] in
theorem uniform_pull {U : Set B} {b : B} (hp : π a = b) (hπ : AnalyticAt ℂ π a)
    (hs : ∀ᶠ z in 𝓝 a, z ∈ S → π z ∈ U) (hu : Uniform U b)
    (he : ∀ᶠ q in 𝓝 a, ∀ f, WeakGerm S q f →
      ∃ g, WeakGerm U (π q) g ∧ ∀ᶠ w in 𝓝 q, w ∈ S → g (π w) = f w) :
    Uniform S a := by
  subst b
  obtain ⟨I,fi,G,hG,hgen⟩ := hu
  refine ⟨I,fi,fun i => G i ∘ π,fun i => weak_comp rfl hπ hs (hG i),?_⟩
  filter_upwards [hπ.eventually_analyticAt,hπ.continuousAt.tendsto.eventually hgen,
    hs.eventually_nhds,he] with q hq hgen' hs' he' f hf
  obtain ⟨g,hg,hge⟩ := he' f hf
  obtain ⟨c,hc,hce⟩ := hgen' _ hg
  refine ⟨fun i => c i ∘ π,fun i => (hc i).comp hq,?_⟩
  filter_upwards [hge,hs',hq.continuousAt.tendsto.eventually hce] with z hz hzs hzc h'
  exact (hz h').symm.trans (hzc (hzs h'))

theorem Chart.push (H : Chart π Z a t c d J) :
    ∀ᶠ q in 𝓝 a, ∀ f, WeakGerm (patch π Z d) q f →
      ∃ g, WeakGerm (good c d) (graph π t q) g ∧
        ∀ᶠ w in 𝓝 q, w ∈ patch π Z d → g (graph π t w) = f w := by
  have hπ := H.dom.hol.continuousAt.tendsto
  rw [H.dom.center] at hπ
  filter_upwards [hπ.eventually H.dom.finiteAt,analytic_near H.dom.space,H.left.eventually_nhds,
    (H.dom.graph_tendsto H.model.hol).eventually H.right.eventually_nhds] with q hq ha hl hr f hf
  by_cases hz : q ∈ Z
  · obtain ⟨u,M,he,hm,hb⟩ := cut_germ hq hz hf
    refine ⟨u ∘ J,⟨M,hm,?_⟩,?_⟩
    · have ht : Tendsto Prod.fst (𝓝 (graph π t q)) (𝓝 (π q)) := continuous_fst.continuousAt
      filter_upwards [hr.eventually_nhds,ht.eventually hb] with w hw hbw hwg
      obtain ⟨hj,hwz,hwe⟩ := hw.self_of_nhds hwg
      obtain ⟨⟨b,hba,hbe⟩,hk⟩ := hbw (J w) ⟨hwz.1,congrArg Prod.fst hwe⟩ hwz
      refine ⟨⟨b ∘ J,hba.comp hj,?_⟩,hk⟩
      filter_upwards [hw,hj.continuousAt.tendsto.eventually hbe] with z hzr hzb hs
      exact hzb (hzr hs).2.1
    · filter_upwards [he,hl] with z he' hl' hs
      rw [Function.comp_apply,hl' hs,he']
  · refine ⟨fun _ => 0,weak_of_analytic _ analyticAt_const,?_⟩
    filter_upwards [analytic_away ha hz] with z h' hs using (h' hs.1).elim

theorem Chart.uniform (H : Chart π Z a t c d J) : Uniform (patch π Z d) a :=
  uniform_pull (H.dom.graph_center t) (H.dom.graph_hol H.model.hol) H.forward
    (H.cover.uniform (q := (0,t a))) H.push

theorem Chart.denominator (H : Chart π Z a t c d J) (hf : WeakGerm (patch π Z d) a f) :
    ∃ u : V → ℂ, AnalyticAt ℂ u a ∧ ∀ᶠ z in 𝓝 a, z ∈ patch π Z d →
      u z = branch c (π z) * f z := by
  obtain ⟨g,hg,he⟩ := H.push.self_of_nhds f hf
  rw [H.dom.graph_center] at hg
  obtain ⟨b,hb,hbe⟩ := H.cover.denominator (q := (0,t a)) hg
  refine ⟨b ∘ graph π t,hb.comp_of_eq (H.dom.graph_hol H.model.hol) (H.dom.graph_center t),?_⟩
  filter_upwards [H.forward,(H.dom.graph_tendsto H.model.hol).eventually hbe,he]
    with z hz hze he' hs
  exact (hze (hz hs)).trans (congrArg (branch c (π z) * ·) (he' hs))

theorem Chart.coherent (H : Chart π Z a t c d J) : CoherentAt (patch π Z d) a := by
  have hπ := H.dom.hol.continuousAt.tendsto
  rw [H.dom.center] at hπ
  refine ⟨H.uniform,denominator_relations (p := a) (S := patch π Z d)
    (d := d ∘ π) (b := branch c ∘ π) H.dom.space
    (H.cover.analytic.comp_of_eq H.dom.hol H.dom.center)
    (Eventually.of_forall fun _ => Iff.rfl) ?_ (fun _ => H.denominator)⟩
  filter_upwards [hπ.eventually H.cover.sep] with z hz hs using hz hs.2

end Oka.Third
