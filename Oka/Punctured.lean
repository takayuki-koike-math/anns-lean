module

public import Oka.Normalization

/-! Bounded extension over a puncture, and the germ induced on a parametrized branch. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Crossing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
open Third Second FiniteMap HolGerm

omit [FiniteDimensional ℂ E] in
theorem vector_zero {g : E → F} {p : E} (hg : AnalyticAt ℂ g p) :
    AnalyticSetAt {z | g z = 0} p := by
  let L := Module.finBasis ℂ F
  refine ⟨_,fun i z => L.coord i (g z),fun i =>
    ((LinearMap.toContinuousLinearMap (L.coord i)).analyticAt (g p)).comp hg,?_⟩
  apply Eventually.of_forall
  intro z
  change g z = 0 ↔ ∀ i, L.coord i (g z) = 0
  constructor
  · intro he i
    rw [he,map_zero]
  · intro he
    have e := L.sum_repr (g z)
    have hu (i) : L.repr (g z) i = 0 := he i
    simpa only [hu,zero_smul,Finset.sum_const_zero] using e.symm

variable [Nontrivial E]

theorem punctured : DensePart ({0}ᶜ : Set E) univ 0 := by
  refine ⟨Eventually.of_forall fun _ _ =>
    ⟨mem_univ _,id,analyticAt_id,Eventually.of_forall fun _ => ⟨mem_univ _,fun _ => rfl⟩⟩,
    Eventually.of_forall ?_,?_⟩
  · intro z _ h
    by_cases hz : z = 0
    · subst z
      obtain ⟨u,hu,hn⟩ := ((h.filter_mono
        (nhdsWithin_le_nhds (s := {(0 : E)}ᶜ))).and self_mem_nhdsWithin).exists
      exact hu hn
    · exact h.self_of_nhds hz
  · apply analytic_congr (vector_zero (g := id) analyticAt_id)
    exact Eventually.of_forall fun z => by simp

omit [FiniteDimensional ℂ E] in
theorem germ_congr {f g : E → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : f =ᶠ[𝓝[≠] 0] g) : ofFun f hf = ofFun g hg := by
  have he' := eventually_nhdsWithin_iff.mp he
  have h0 : f 0 = g 0 := by
    apply dense_value (S := {(0 : E)}ᶜ) _ hf.continuousAt hg.continuousAt he'
    intro h
    obtain ⟨u,hu,hn⟩ := ((h.filter_mono
      (nhdsWithin_le_nhds (s := {(0 : E)}ᶜ))).and self_mem_nhdsWithin).exists
    exact hu hn
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [he'] with z hz
  by_cases e : z = 0
  · exact e.symm ▸ h0
  exact hz e

variable {Z : Set F} (ι : E → F) (h0 : ι 0 = 0)
variable (ha : ∀ x, AnalyticAt ℂ ι x) (hi : ∀ x, x ≠ 0 → ι x ∈ smooth Z)

include h0 ha hi in
omit [FiniteDimensional ℂ F] in
theorem axis_extend {f : F → ℂ} (hf : WeakGerm (smooth Z) 0 f) :
    ∃ g : E → ℂ, AnalyticAt ℂ g 0 ∧ g =ᶠ[𝓝[≠] 0] f ∘ ι := by
  have ht : Tendsto ι (𝓝 0) (𝓝 0) := h0 ▸ (ha 0).continuousAt.tendsto
  obtain ⟨M,hm,he⟩ := hf
  have hp : WeakGerm ({0}ᶜ : Set E) 0 (f ∘ ι) := by
    refine ⟨M,hm,?_⟩
    filter_upwards [ht.eventually he] with z hz hn
    obtain ⟨⟨g,hg,hge⟩,hb⟩ := hz (hi z hn)
    refine ⟨⟨g ∘ ι,hg.comp (ha z),?_⟩,hb⟩
    filter_upwards [(ha z).continuousAt.tendsto.eventually hge] with u hu hnu using hu (hi u hnu)
  obtain ⟨g,hg,hge⟩ := punctured.extend_smooth
    ⟨mem_univ _,id,analyticAt_id,Eventually.of_forall fun _ => ⟨mem_univ _,fun _ => rfl⟩⟩ hp
  exact ⟨g,hg,eventually_nhdsWithin_iff.mpr hge⟩

include h0 ha hi in
omit [FiniteDimensional ℂ F] in
theorem axis_exists (a : WeakLocal Z 0) :
    ∃ b : HolGerm E, ∀ f (hf : WeakGerm (smooth Z) 0 f), weakClass hf = a →
      b.representative =ᶠ[𝓝[≠] 0] f ∘ ι := by
  obtain ⟨f,hf,rfl⟩ := weak_surj a
  obtain ⟨g,hg,he⟩ := axis_extend ι h0 ha hi hf
  let b := ofFun g hg
  have hrep : b.representative =ᶠ[𝓝 0] g := Germ.coe_eq.mp b.representative_germ
  refine ⟨b,?_⟩
  intro k hk hk'
  have e := (weak_eq hf hk).mp hk'.symm
  have ht : Tendsto ι (𝓝 0) (𝓝 0) := h0 ▸ (ha 0).continuousAt.tendsto
  refine ((hrep.filter_mono nhdsWithin_le_nhds).trans he).trans ?_
  exact eventually_nhdsWithin_iff.mpr ((ht.eventually e).mono fun x hx hn => hx (hi _ hn))

def axisFn (a : WeakLocal Z 0) := (axis_exists ι h0 ha hi a).choose

omit [FiniteDimensional ℂ F] in
theorem axis_compute {f : F → ℂ} (hf : WeakGerm (smooth Z) 0 f) {g : E → ℂ}
    (hg : AnalyticAt ℂ g 0) (he : g =ᶠ[𝓝[≠] 0] f ∘ ι) :
    axisFn ι h0 ha hi (weakClass hf) = ofFun g hg := by
  let b := axisFn ι h0 ha hi (weakClass hf)
  refine Eq.trans (show b = ofFun b.representative b.representative_analytic from
    Subtype.ext b.representative_germ.symm) ?_
  exact germ_congr _ _ (((axis_exists ι h0 ha hi _).choose_spec f hf rfl).trans he.symm)

def axisHom : WeakLocal Z 0 →+* HolGerm E where
  toFun := (axisFn ι h0 ha hi)
  map_one' := axis_compute ι h0 ha hi (f := fun _ => 1) (weak_of_analytic _ analyticAt_const)
    (g := fun _ => 1) analyticAt_const (Eventually.of_forall fun _ => rfl)
  map_zero' := axis_compute ι h0 ha hi (f := fun _ => 0) (weak_of_analytic _ analyticAt_const)
    (g := fun _ => 0) analyticAt_const (Eventually.of_forall fun _ => rfl)
  map_add' := by
    intro a b
    obtain ⟨f,hf,rfl⟩ := weak_surj a
    obtain ⟨g,hg,rfl⟩ := weak_surj b
    obtain ⟨u,hu,heu⟩ := axis_extend ι h0 ha hi hf
    obtain ⟨v,hv,hev⟩ := axis_extend ι h0 ha hi hg
    rw [axis_compute ι h0 ha hi hf hu heu,axis_compute ι h0 ha hi hg hv hev]
    apply axis_compute ι h0 ha hi (hf.add hg) (hu.add hv)
    filter_upwards [heu,hev] with t ht ht' using congrArg₂ (·+·) ht ht'
  map_mul' := by
    intro a b
    obtain ⟨f,hf,rfl⟩ := weak_surj a
    obtain ⟨g,hg,rfl⟩ := weak_surj b
    obtain ⟨u,hu,heu⟩ := axis_extend ι h0 ha hi hf
    obtain ⟨v,hv,hev⟩ := axis_extend ι h0 ha hi hg
    rw [axis_compute ι h0 ha hi hf hu heu,axis_compute ι h0 ha hi hg hv hev]
    apply axis_compute ι h0 ha hi (hf.mul hg) (hu.mul hv)
    filter_upwards [heu,hev] with t ht ht' using congrArg₂ (·*·) ht ht'

end Oka.Crossing
