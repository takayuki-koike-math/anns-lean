module

public import Oka.SmoothParam

/-! The pullback to the parameter is a ring equivalence on weak germs. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {S Z : Set V} {p : V} {π : E → V} {τ : V → E} {d : E → ℂ}
open HolGerm
namespace SmoothParam
variable (h : SmoothParam Z S p π τ d)

include h in
theorem pull_exists (a : WeakLocal Z p) :
    ∃ b : HolGerm E, ∀ f (hf : WeakGerm (smooth Z) p f), weakClass hf = a →
      ∀ᶠ t in 𝓝 0, d t ≠ 0 → b.representative t = f (π t) := by
  obtain ⟨f,hf,rfl⟩ := weak_surj a
  obtain ⟨g,hg,he⟩ := h.extend hf
  let b := ofFun g hg
  have hrep : b.representative =ᶠ[𝓝 0] g := Germ.coe_eq.mp b.representative_germ
  refine ⟨b,?_⟩
  intro k hk hk'
  have e := (weak_eq hf hk).mp hk'.symm
  filter_upwards [hrep,he,h.tendsto.eventually e,h.tendsto.eventually h.part.sub,h.forward]
    with t ht ha heq hs ht' hd
  exact ht.trans ((ha hd).trans (heq (hs (ht' hd).1)))

def pullFn (a : WeakLocal Z p) := (h.pull_exists a).choose

theorem pull_compute {f : V → ℂ} (hf : WeakGerm (smooth Z) p f) {g : E → ℂ}
    (hg : AnalyticAt ℂ g 0) (he : ∀ᶠ t in 𝓝 0, d t ≠ 0 → g t = f (π t)) :
    h.pullFn (weakClass hf) = ofFun g hg := by
  let b := h.pullFn (weakClass hf)
  refine Eq.trans (show b = ofFun b.representative b.representative_analytic from
    Subtype.ext b.representative_germ.symm) ?_
  apply h.eq_on_source
  filter_upwards [(h.pull_exists _).choose_spec f hf rfl,he] with t ht ht' hd
  exact (ht hd).trans (ht' hd).symm

def pullRing : WeakLocal Z p →+* HolGerm E where
  toFun := h.pullFn
  map_one' := h.pull_compute (f := fun _ => 1) (weak_of_analytic _ analyticAt_const)
    (g := fun _ => 1) analyticAt_const (Eventually.of_forall fun _ _ => rfl)
  map_zero' := h.pull_compute (f := fun _ => 0) (weak_of_analytic _ analyticAt_const)
    (g := fun _ => 0) analyticAt_const (Eventually.of_forall fun _ _ => rfl)
  map_add' := by
    intro a b
    obtain ⟨f,hf,rfl⟩ := weak_surj a
    obtain ⟨g,hg,rfl⟩ := weak_surj b
    obtain ⟨u,hu,heu⟩ := h.extend hf
    obtain ⟨v,hv,hev⟩ := h.extend hg
    rw [h.pull_compute hf hu heu,h.pull_compute hg hv hev]
    apply h.pull_compute (hf.add hg) (hu.add hv)
    filter_upwards [heu,hev] with t ht ht' hd using congrArg₂ (·+·) (ht hd) (ht' hd)
  map_mul' := by
    intro a b
    obtain ⟨f,hf,rfl⟩ := weak_surj a
    obtain ⟨g,hg,rfl⟩ := weak_surj b
    obtain ⟨u,hu,heu⟩ := h.extend hf
    obtain ⟨v,hv,hev⟩ := h.extend hg
    rw [h.pull_compute hf hu heu,h.pull_compute hg hv hev]
    apply h.pull_compute (hf.mul hg) (hu.mul hv)
    filter_upwards [heu,hev] with t ht ht' hd using congrArg₂ (·*·) (ht hd) (ht' hd)

theorem pull_bijective : Function.Bijective h.pullRing := by
  constructor
  · intro a b he
    obtain ⟨f,hf,rfl⟩ := weak_surj a
    obtain ⟨g,hg,rfl⟩ := weak_surj b
    have hu : ∀ᶠ t in 𝓝 0, d t ≠ 0 → (h.pullRing (weakClass hf)).representative t = f (π t) :=
      (h.pull_exists _).choose_spec f hf rfl
    have hv : ∀ᶠ t in 𝓝 0, d t ≠ 0 → (h.pullRing (weakClass hg)).representative t = g (π t) :=
      (h.pull_exists _).choose_spec g hg rfl
    rw [he] at hu
    have he' : ∀ᶠ z in 𝓝 p, z ∈ S → f z = g z := by
      filter_upwards [eventually_nhdsWithin_iff.mp (h.small.eventually (hu.and hv)),h.backward]
        with z hz hr hs
      obtain ⟨_,hd,hπ⟩ := hr hs
      simpa only [hπ] using ((hz hs).1 hd).symm.trans ((hz hs).2 hd)
    apply (weak_eq hf hg).mpr
    filter_upwards [h.part.near,hf.near,hg.near,he'.eventually_nhds] with z hz hf' hg' h' hs
    exact dense_agree (hz.dense.self_of_nhds hs.1) hz.sub hs (hf'.reg hs) (hg'.reg hs) h'
  · intro a
    obtain ⟨f,hf,he⟩ := h.descend a.representative_analytic
    exact ⟨weakClass hf,(h.pull_compute hf a.representative_analytic
      (he.mono fun _ ht hd => (ht hd).symm)).trans (Subtype.ext a.representative_germ)⟩

def pullEquiv : WeakLocal Z p ≃+* HolGerm E := RingEquiv.ofBijective h.pullRing h.pull_bijective

def normalization (hZ : AnalyticSetAt Z p) : Normalization Z p ≃+* HolGerm E :=
  (normalizationEquiv hZ).symm.toRingEquiv.trans h.pullEquiv

theorem regular_value {f : V → ℂ} (hf : AnalyticAt ℂ f p) :
    h.pullEquiv (algebraMap (LocalRing Z p) (WeakLocal Z p) (residue Z p (germAt f p hf))) =
      ofFun (f ∘ π) (hf.comp_of_eq h.hol h.center) := by
  rw [scalar_germ]
  exact h.pull_compute _ _ (Eventually.of_forall fun _ _ => rfl)

end SmoothParam

end Oka.Third
