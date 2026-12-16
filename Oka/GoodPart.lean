module

public import Oka.SimpleRoot
public import Oka.AnalyticImage

/-! Discarding an auxiliary divisor and restricting to one point of a monic cover. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
open Weak
variable {n : ℕ} {p : V} {q : V × ℂ} {c : Fin (n+1) → V → ℂ} {d : V → ℂ}
variable {f : V × ℂ → ℂ}

def good (c : Fin (n+1) → V → ℂ) (d : V → ℂ) : Set (V × ℂ) :=
  {z | z ∈ hypersurface c ∧ d z.1 ≠ 0}

omit [FiniteDimensional ℂ V] in
theorem model_analytic_set (hc : ∀ i, AnalyticAt ℂ (c i) q.1) :
    AnalyticSetAt (hypersurface c) q :=
  ⟨1,fun _ => polynomialFamily c,fun _ => polynomialFamily_analytic c _ hc,
    by simp [hypersurface]⟩

theorem good_dense (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) q.1)
    (hd : AnalyticAt ℂ d q.1) (hn : ∃ᶠ x in 𝓝 q.1, d x ≠ 0)
    (hs : ∀ᶠ x in 𝓝 q.1, d x ≠ 0 → branch c x ≠ 0) :
    DensePart (good c d) (hypersurface c) q := by
  have hπ : Tendsto Prod.fst (𝓝 q) (𝓝 q.1) := continuous_fst.continuousAt
  have hca := hπ.eventually (Filter.eventually_all.mpr (fun i => (hc i).eventually_analyticAt))
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hca,hπ.eventually hs] with z hz hh hg
    exact simple_smooth ht hz hg.1 (hh hg.2)
  · filter_upwards [hca,hπ.eventually (dense_near hd hn)] with z hz hh hZ h
    apply hh
    filter_upwards [lift_root ht hz hZ h] with x hx hdx
    obtain ⟨y,hy,hy'⟩ := hx
    exact hy' ⟨hy,hdx⟩
  · rw [show hypersurface c \ good c d = {z | z ∈ hypersurface c ∧ d z.1 = 0} by
      ext z; simp [good]]
    exact (model_analytic_set hc).cut (hd.comp_of_eq analyticAt_fst rfl)

omit [FiniteDimensional ℂ V] in
theorem good_germ (hf : WeakAt c f q.1) (hs : ∀ᶠ x in 𝓝 q.1, d x ≠ 0 → branch c x ≠ 0) :
    WeakGerm (good c d) q f := by
  obtain ⟨M,hm,hf⟩ := hf
  have hπ : Tendsto Prod.fst (𝓝 q) (𝓝 q.1) := continuous_fst.continuousAt
  refine ⟨M,hm,?_⟩
  filter_upwards [hπ.eventually hf,hπ.eventually hs] with z hz hs' hg
  obtain ⟨⟨a,ha,he⟩,hb⟩ := hz (hs' hg.2) z.2 hg.1
  exact ⟨⟨a,ha,he.mono (fun _ hw hh => hw hh.1)⟩,hb⟩

omit [FiniteDimensional ℂ V] in
theorem weak_whole (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) p)
    (hf : ∀ y, (p,y) ∈ hypersurface c → WeakGerm (good c (branch c)) (p,y) f) :
    WeakAt c f p := by
  let S := {y | (p,y) ∈ hypersurface c}
  let : Fintype S := (finite_roots ht p).fintype
  choose M hm he using fun y : S => hf y y.property
  let K := ∑ y, M y
  have h := all_roots_near hc ht (B := fun z => z ∈ good c (branch c) →
      Regular (good c (branch c)) f z ∧ ‖f z‖ ≤ K) (by
    intro y hy
    filter_upwards [he ⟨y,hy⟩] with z hz hg
    exact ⟨(hz hg).1,(hz hg).2.trans (Finset.single_le_sum (f := M)
      (fun i _ => hm i) (Finset.mem_univ _))⟩)
  refine ⟨K,Finset.sum_nonneg (fun i _ => hm i),?_⟩
  filter_upwards [h,(branch_analytic hc).eventually_analyticAt] with x hx ha hb y hy
  obtain ⟨⟨u,hu,hue⟩,hk⟩ := hx y hy ⟨hy,hb⟩
  refine ⟨⟨u,hu,?_⟩,hk⟩
  have hp : Tendsto Prod.fst (𝓝 (x,y)) (𝓝 x) := continuous_fst.continuousAt
  filter_upwards [hue,hp.eventually (ha.continuousAt.eventually_ne hb)] with z hz hne hs
  exact hz ⟨hs,hne⟩

omit [FiniteDimensional ℂ V] in
theorem isolate_point (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) q.1) (hf : WeakGerm (good c (branch c)) q f) :
    ∃ g, WeakAt c g q.1 ∧ g =ᶠ[𝓝 q] f := by
  obtain ⟨U,hU,hd⟩ := ((finite_roots ht q.1).insert q.2).t2_separation
  let g := fun z : V × ℂ => if z.2 ∈ U q.2 then f z else 0
  have he : g =ᶠ[𝓝 q] f := by
    have hw : Tendsto Prod.snd (𝓝 q) (𝓝 q.2) := continuous_snd.continuousAt
    filter_upwards [hw.eventually ((hU q.2).2.mem_nhds (hU q.2).1)] with z hz using ite_eq_left hz
  refine ⟨g,weak_whole ht hc ?_,he⟩
  intro y hy
  by_cases hy' : y = q.2
  · subst y
    exact hf.congr (he.symm.mono fun _ h _ => h)
  · apply (weak_of_analytic _ (f := fun _ => 0) analyticAt_const).congr
    have hw : Tendsto Prod.snd (𝓝 (q.1,y)) (𝓝 y) := continuous_snd.continuousAt
    filter_upwards [hw.eventually ((hU y).2.mem_nhds (hU y).1)] with z hz _
    symm
    exact ite_eq_right (fun h => hy' (hd.elim_set (mem_insert_of_mem _ hy)
      (mem_insert _ _) z.2 hz h))

structure SimpleCover (c : Fin (n+1) → V → ℂ) (d : V → ℂ) (p : V) : Prop where
  pos : 0 < n
  top : ∀ x, c (Fin.last n) x = 1
  coeff : ∀ i, AnalyticAt ℂ (c i) p
  analytic : AnalyticAt ℂ d p
  nz : ∃ᶠ x in 𝓝 p, d x ≠ 0
  sep : ∀ᶠ x in 𝓝 p, d x ≠ 0 → branch c x ≠ 0

omit [FiniteDimensional ℂ V] in
theorem SimpleCover.near (h : SimpleCover c d p) : ∀ᶠ x in 𝓝 p, SimpleCover c d x := by
  filter_upwards [Filter.eventually_all.mpr (fun i => (h.coeff i).eventually_analyticAt),
    h.analytic.eventually_analyticAt,dense_near h.analytic h.nz,h.sep.eventually_nhds]
    with x hc hd hn hs using ⟨h.pos,h.top,hc,hd,hn,hs⟩

theorem SimpleCover.dense (h : SimpleCover c d q.1) :
    DensePart (good c d) (hypersurface c) q :=
  good_dense h.top h.coeff h.analytic h.nz h.sep

theorem SimpleCover.extend (h : SimpleCover c d q.1) (hf : WeakGerm (good c d) q f) :
    ∃ g, WeakAt c g q.1 ∧ ∀ᶠ z in 𝓝 q, z ∈ good c d → g z = f z := by
  obtain ⟨u,hu,he⟩ := (h.dense (q := q)).extend hf
  have hπ : Tendsto Prod.fst (𝓝 q) (𝓝 q.1) := continuous_fst.continuousAt
  have hsub : ∀ᶠ z in 𝓝 q, z ∈ good c (branch c) → z ∈ smooth (hypersurface c) := by
    filter_upwards [hπ.eventually h.near] with z hz hg using simple_smooth hz.top hz.coeff hg.1 hg.2
  obtain ⟨g,hg,hge⟩ := isolate_point h.top h.coeff (hu.restrict hsub)
  exact ⟨g,hg,(he.and hge).mono (fun _ hz h' => hz.2.trans (hz.1 h'))⟩

theorem SimpleCover.denominator (h : SimpleCover c d q.1) (hf : WeakGerm (good c d) q f) :
    ∃ u : V × ℂ → ℂ, AnalyticAt ℂ u q ∧
      ∀ᶠ z in 𝓝 q, z ∈ good c d → u z = branch c z.1 * f z := by
  obtain ⟨g,hg,hge⟩ := h.extend hf
  obtain ⟨_,Q,hQ,hQe⟩ := common_denominator h.pos h.top h.coeff
  obtain ⟨r,hr,he⟩ := hQe g hg
  have hπ : Tendsto Prod.fst (𝓝 q) (𝓝 q.1) := continuous_fst.continuousAt
  refine ⟨fun z => Q z * (vectorPoly r z.1).eval z.2,(hQ q.2).mul (vector_analytic _ hr q.2),?_⟩
  filter_upwards [hge,hπ.eventually he,hπ.eventually h.sep] with z hz he' hs hg'
  rw [he' (hs hg'.2) z.2 hg'.1,hz hg']

theorem SimpleCover.uniform (h : SimpleCover c d q.1) : Uniform (good c d) q := by
  obtain ⟨m,G,hG,hgen⟩ := uniform_generation h.pos h.top h.coeff
  have hπ : Tendsto Prod.fst (𝓝 q) (𝓝 q.1) := continuous_fst.continuousAt
  refine ⟨Fin m,inferInstance,G,fun i => good_germ (hG i) h.sep,?_⟩
  filter_upwards [hπ.eventually h.near,hπ.eventually hgen] with w hw hwg f hf
  obtain ⟨g,hg,hge⟩ := hw.extend (q := w) hf
  obtain ⟨a,ha,he⟩ := hwg g hg
  have hp : Tendsto Prod.fst (𝓝 w) (𝓝 w.1) := continuous_fst.continuousAt
  refine ⟨fun i z => a i z.1,fun i => (ha i).comp_of_eq analyticAt_fst rfl,?_⟩
  filter_upwards [hge,hp.eventually he,hp.eventually hw.sep] with z hz he' hs hg'
  exact (hz hg').symm.trans (he' (hs hg'.2) z.2 hg'.1)

end Oka.Third
