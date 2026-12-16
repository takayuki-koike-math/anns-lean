module

public import Oka.Graph

/-! Weak holomorphy along a subset. For an analytic set Z the intended subset is its regular locus. -/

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

/-- A germ of a function on S, locally holomorphic there and locally bounded
even when p lies on the boundary. All values outside S are ignored. -/
def WeakGerm (S : Set V) (p : V) (f : V → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 p, z ∈ S → Regular S f z ∧ ‖f z‖ ≤ M

def Combination (S : Set V) (p : V) (G : I → V → ℂ) (f : V → ℂ) : Prop :=
  ∃ a : I → V → ℂ, (∀ i, AnalyticAt ℂ (a i) p) ∧
    ∀ᶠ z in 𝓝 p, z ∈ S → f z = ∑ i, a i z * G i z

def Uniform (S : Set V) (p : V) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (G : I → V → ℂ), (∀ i, WeakGerm S p (G i)) ∧
    ∀ᶠ q in 𝓝 p, ∀ f, WeakGerm S q f → Combination S q G f

def Relations (S : Set V) (p : V) : Prop :=
  ∀ {I : Type} [Fintype I] (f : I → V → ℂ), (∀ i, WeakGerm S p (f i)) →
    Restricts p (fun z v => z ∈ S → LinearTest f z v)

def CoherentAt (S : Set V) (p : V) := Uniform S p ∧ Relations S p

theorem WeakGerm.near (h : WeakGerm S p f) : ∀ᶠ q in 𝓝 p, WeakGerm S q f := by
  obtain ⟨M,hm,he⟩ := h
  exact he.eventually_nhds.mono (fun _ hx => ⟨M,hm,hx⟩)

theorem WeakGerm.reg (h : WeakGerm S p f) (hp : p ∈ S) : Regular S f p :=
  (h.choose_spec.2.self_of_nhds hp).1

theorem WeakGerm.congr (hf : WeakGerm S p f)
    (he : ∀ᶠ z in 𝓝 p, z ∈ S → f z = g z) : WeakGerm S p g := by
  obtain ⟨M,hm,h⟩ := hf
  refine ⟨M,hm,?_⟩
  filter_upwards [h,he.eventually_nhds] with z hz he' hzs
  obtain ⟨⟨a,ha,hae⟩,hb⟩ := hz hzs
  refine ⟨⟨a,ha,?_⟩,by rwa [← he'.self_of_nhds hzs]⟩
  filter_upwards [hae,he'] with w hw hw' hws using (hw hws).trans (hw' hws)

theorem WeakGerm.restrict (hf : WeakGerm S p f) (he : ∀ᶠ z in 𝓝 p, z ∈ T → z ∈ S) :
    WeakGerm T p f := by
  obtain ⟨M,hm,h⟩ := hf
  refine ⟨M,hm,?_⟩
  filter_upwards [h,he.eventually_nhds] with z hz he' hzs
  obtain ⟨⟨a,ha,hae⟩,hb⟩ := hz (he'.self_of_nhds hzs)
  refine ⟨⟨a,ha,?_⟩,hb⟩
  filter_upwards [hae,he'] with w hw hw' hws using hw (hw' hws)

theorem weak_of_analytic (S : Set V) (hf : AnalyticAt ℂ f p) : WeakGerm S p f := by
  refine ⟨‖f p‖+1,by positivity,?_⟩
  filter_upwards [hf.eventually_analyticAt,hf.continuousAt.norm.eventually_lt_const (lt_add_one _)]
    with z hz hb _ using ⟨⟨f,hz,Eventually.of_forall fun _ _ => rfl⟩,hb.le⟩

theorem WeakGerm.add (hf : WeakGerm S p f) (hg : WeakGerm S p g) : WeakGerm S p (f+g) := by
  obtain ⟨M,hm,hf⟩ := hf
  obtain ⟨N,hn,hg⟩ := hg
  refine ⟨M+N,by positivity,?_⟩
  filter_upwards [hf,hg] with z hz hz' hs
  obtain ⟨⟨a,ha,hae⟩,hb⟩ := hz hs
  obtain ⟨⟨b,hb',hbe⟩,hc⟩ := hz' hs
  refine ⟨⟨a+b,ha.add hb',?_⟩,(norm_add_le ..).trans (add_le_add hb hc)⟩
  filter_upwards [hae,hbe] with w hw hw' hs' using congrArg₂ (·+·) (hw hs') (hw' hs')

theorem WeakGerm.mul (hf : WeakGerm S p f) (hg : WeakGerm S p g) : WeakGerm S p (f*g) := by
  obtain ⟨M,hm,hf⟩ := hf
  obtain ⟨N,hn,hg⟩ := hg
  refine ⟨M*N,by positivity,?_⟩
  filter_upwards [hf,hg] with z hz hz' hs
  obtain ⟨⟨a,ha,hae⟩,hb⟩ := hz hs
  obtain ⟨⟨b,hb',hbe⟩,hc⟩ := hz' hs
  refine ⟨⟨a*b,ha.mul hb',?_⟩,?_⟩
  · filter_upwards [hae,hbe] with w hw hw' hs' using congrArg₂ (·*·) (hw hs') (hw' hs')
  · rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul hb hc (norm_nonneg _) hm

theorem WeakGerm.neg (hf : WeakGerm S p f) : WeakGerm S p (-f) := by
  rw [← neg_one_mul]
  exact (weak_of_analytic S (analyticAt_const.neg)).mul hf

omit [Fintype I] in
theorem weak_sum (s : Finset I) (a : I → V → ℂ) (ha : ∀ i, WeakGerm S p (a i)) :
    WeakGerm S p (fun z => ∑ i ∈ s, a i z) := by
  simp only [← Finset.sum_apply]
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact weak_of_analytic _ analyticAt_const
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (ha i).add ih

theorem Combination.weak {G : I → V → ℂ} (h : Combination S p G f)
    (hG : ∀ i, WeakGerm S p (G i)) : WeakGerm S p f := by
  obtain ⟨a,ha,he⟩ := h
  apply (weak_sum _ (fun i => a i * G i) (fun i => (weak_of_analytic S (ha i)).mul (hG i))).congr
  exact he.mono fun _ h hs => (h hs).symm

end Oka.Third
