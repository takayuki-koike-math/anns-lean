module

public import Oka.Normalization

/-! Compute normalization by a smooth parametrization which is invertible on a dense open part. -/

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

/-- The parameter neighbourhood lies over the analytic germ at p. Off d = 0,
the inverse τ is defined on the chosen dense open part S of Z. -/
structure SmoothParam (Z S : Set V) (p : V) (π : E → V) (τ : V → E) (d : E → ℂ) : Prop where
  part : DensePart S Z p
  center : π 0 = p
  hol : AnalyticAt ℂ π 0
  divisor : AnalyticAt ℂ d 0
  nz : ¬ ∀ᶠ t in 𝓝 0, d t = 0
  forward : ∀ᶠ t in 𝓝 0, d t ≠ 0 → π t ∈ S ∧ τ (π t) = t
  backward : ∀ᶠ z in 𝓝 p, z ∈ S → AnalyticAt ℂ τ z ∧ d (τ z) ≠ 0 ∧ π (τ z) = z
  small : Tendsto τ (𝓝[S] p) (𝓝 0)

namespace SmoothParam

variable (h : SmoothParam Z S p π τ d)
include h

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem tendsto : Tendsto π (𝓝 0) (𝓝 p) := h.center ▸ h.hol.continuousAt.tendsto

theorem extend {f : V → ℂ} (hf : WeakGerm (smooth Z) p f) :
    ∃ g, AnalyticAt ℂ g (0 : E) ∧ ∀ᶠ t in 𝓝 0, d t ≠ 0 → g t = f (π t) := by
  obtain ⟨M,_,he⟩ := hf
  apply Extension.riemann (d := d) (f := f ∘ π) (M := M) h.divisor
  filter_upwards [h.forward.eventually_nhds,h.hol.eventually_analyticAt,h.tendsto.eventually he,
    h.tendsto.eventually h.part.sub.eventually_nhds,h.divisor.eventually_analyticAt] with t ht ha hhe hs hdt hd
  have hz := hs.self_of_nhds (ht.self_of_nhds hd).1
  obtain ⟨⟨g,hg,hge⟩,hb⟩ := hhe hz
  refine ⟨(hg.comp ha).congr ?_,hb⟩
  filter_upwards [ha.continuousAt.tendsto.eventually hge,ht,hdt.continuousAt.eventually_ne hd,
      ha.continuousAt.tendsto.eventually hs] with u hu hu' hn hs'
  exact hu (hs' (hu' hn).1)

omit [FiniteDimensional ℂ E] in
theorem descend {g : E → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∃ f, WeakGerm (smooth Z) p f ∧ ∀ᶠ t in 𝓝 0, d t ≠ 0 → f (π t) = g t := by
  have hb := h.small.eventually (hg.eventually_analyticAt.and
    (hg.continuousAt.norm.eventually_lt_const (lt_add_one _)))
  have hw : WeakGerm S p (g ∘ τ) := by
    refine ⟨‖g 0‖ + 1,by positivity,?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp hb,h.backward] with z hz hr hs
    exact ⟨⟨g ∘ τ,(hz hs).1.comp (hr hs).1,Eventually.of_forall fun _ _ => rfl⟩,(hz hs).2.le⟩
  obtain ⟨f,hf,he⟩ := h.part.extend hw
  refine ⟨f,hf,?_⟩
  filter_upwards [h.forward,h.tendsto.eventually he] with t ht ht' hd
  rw [ht' (ht hd).1,Function.comp_apply,(ht hd).2]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem eq_on_source {g k : E → ℂ} (hg : AnalyticAt ℂ g 0) (hk : AnalyticAt ℂ k 0)
    (he : ∀ᶠ t in 𝓝 0, d t ≠ 0 → g t = k t) : ofFun g hg = ofFun k hk := by
  have hd : ofFun d h.divisor ≠ 0 := mt (germ_zero_iff h.divisor).mp h.nz
  apply mul_left_cancel₀ hd
  apply Subtype.ext
  change ((d * g : E → ℂ) : Germ (𝓝 (0 : E)) ℂ) = ((d * k : E → ℂ) : Germ (𝓝 (0 : E)) ℂ)
  apply Germ.coe_eq.mpr
  filter_upwards [he] with t ht
  by_cases h' : d t = 0
  · simp [h']
  simp [ht h']

end SmoothParam

end Oka.Third
