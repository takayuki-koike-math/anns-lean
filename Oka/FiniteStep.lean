module

public import Oka.FibreRelations

/-! Composition of uniform systems of generators, and the induction step for finite maps. -/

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

variable {π : V → B} {Z : Set V}

theorem spans_of_family {I : Type} [Fintype I] {p : B}
    (G : I → V → ℂ) (hg : ∀ i, ∀ z, AnalyticAt ℂ (G i) z)
    (he : ∀ᶠ q in 𝓝 p, ∀ f : V → V → ℂ, (∀ z ∈ Z, π z = q → AnalyticAt ℂ (f z) z) →
      ∃ c : I → B → ℂ, (∀ i, AnalyticAt ℂ (c i) q) ∧
        ∀ z ∈ Z, π z = q → ∀ᶠ w in 𝓝 z, w ∈ Z → f z w = ∑ i, c i (π w) * G i w) :
    Spans π Z p := by
  let e := Fintype.equivFin I
  refine ⟨_, fun i => G (e.symm i), fun i => hg _, ?_⟩
  filter_upwards [he] with q hq f hf
  obtain ⟨c,hc,he⟩ := hq f hf
  refine ⟨fun i => c (e.symm i), fun i => hc _, fun z hz hq => ?_⟩
  filter_upwards [he z hz hq] with w hw hw'
  exact (hw hw').trans (e.symm.sum_comp (fun i => c i (π w) * G i w)).symm

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]

theorem spans_comp {ρ : U → V} {T : Set U} (hr : Continuous ρ)
    (hr' : ∀ z, AnalyticAt ℂ ρ z)
    (hs : Shrinks π (ρ '' T)) (hπ : Spans π (ρ '' T) 0)
    (hρ : Spans ρ T 0) : Spans (π ∘ ρ) T 0 := by
  obtain ⟨m,G,hG,hg⟩ := hπ
  obtain ⟨n,H,hH,hh⟩ := hρ
  apply spans_of_family (fun i : Fin n × Fin m => fun z => G i.2 (ρ z) * H i.1 z)
    (fun i z => ((hG _ _).comp (hr' z)).mul (hH _ z))
  filter_upwards [hg, hs hh] with q hq hq' f hf
  have lift (x : V) (hx : x ∈ ρ '' T) (he : π x = q) :=
    hq' x hx he f (fun z hz hrz => hf z hz (show π (ρ z) = q by rw [hrz, he]))
  choose! a ha hae using lift
  choose b hb hbe using fun i => hq (fun x => a x i) (fun x hx he => ha x hx he i)
  refine ⟨fun i => b i.1 i.2, fun _ => hb _ _, ?_⟩
  intro z hz hzq
  have hx : ρ z ∈ ρ '' T := ⟨z,hz,rfl⟩
  have ht := Filter.eventually_all.mpr (fun i => hbe i _ hx hzq)
  filter_upwards [hae _ hx hzq z hz rfl, (hr.tendsto z).eventually ht] with w hw hwe hw'
  rw [hw hw', Fintype.sum_prod_type]
  simp only [hwe, show ρ w ∈ ρ '' T from ⟨w,hw',rfl⟩, Function.comp_apply,
    Finset.sum_mul, mul_assoc]

variable {T : Set (V × ℂ)}

theorem Model.spans [FiniteDimensional ℂ V] (M : Model T) :
    Spans Prod.fst T 0 := by
  apply spans_of_family (fun i : Fin (M.d+1) => fun z : V × ℂ => z.2 ^ i.val)
    (fun i _ => analyticAt_snd.pow _)
  filter_upwards [M.eqn.eventually_nhds, Filter.eventually_all.mpr
    (fun i => (M.analytic i).eventually_analyticAt)] with q he hc f hf
  have hsub : {y | (q,y) ∈ T} ⊆ {y | polynomialFamily M.c (q,y) = 0} :=
    fun y hy => ((he.self_of_nhds y).mp hy).1
  obtain ⟨r,hr,hr'⟩ := interpolate_germs hc M.top _ ((finite_roots M.top q).subset hsub)
    (fun y => f (q,y)) (fun y hy => hf (q,y) hy rfl)
  refine ⟨r,hr,?_⟩
  rintro ⟨x,y⟩ hy rfl
  have ht : Tendsto Prod.fst (𝓝 (x,y)) (𝓝 x) := continuous_fst.continuousAt
  filter_upwards [hr' y hy, ht.eventually he] with z hz hez hT
  rw [← hz ((hez z.2).mp hT).1, polynomialFamily_eq_sum]

theorem Works.step [FiniteDimensional ℂ V] (h : Works π) : Works (π ∘ Prod.fst : V × ℂ → B) := by
  have prep {T : Set (V × ℂ)} (hT : AnalyticSetAt T 0) (hs : Shrinks (π ∘ Prod.fst) T) :
      Nonempty (Model T) ∧ Shrinks π (Prod.fst '' T) := by
    constructor
    · apply exists_model hT
      intro F hf
      have ht : Tendsto π (𝓝 0) (𝓝 0) := by simpa only [h.zero] using h.cont.tendsto 0
      filter_upwards [ht.eventually (hs hf)] with x hx z hz hzx
      exact hx z hz (congrArg π hzx)
    · intro F hf
      have ht : Tendsto Prod.fst (𝓝 (0 : V × ℂ)) (𝓝 (0 : V)) := continuous_fst.continuousAt
      filter_upwards [hs (ht.eventually hf)] with x hx
      rintro _ ⟨z,hz,rfl⟩ hz'
      exact hx z hz hz'
  refine ⟨h.zero, h.cont.comp continuous_fst, ?_, ?_, ?_⟩
  · intro T hT hs
    obtain ⟨⟨M⟩,ht⟩ := prep hT hs
    have ht' := h.image M.image_analytic ht
    rw [Set.image_image] at ht'
    exact ht'
  · intro T hT hs
    obtain ⟨⟨M⟩,ht⟩ := prep hT hs
    exact spans_comp continuous_fst (fun _ => analyticAt_fst) ht (h.spans M.image_analytic ht) M.spans
  · intro T hT hs
    obtain ⟨⟨M⟩,ht⟩ := prep hT hs
    exact M.relations h ht

end Oka.FiniteMap
