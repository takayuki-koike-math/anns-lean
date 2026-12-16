module

public import Oka.AnalyticAtlas

/-! Local presentations in arbitrary finite-dimensional complex normed models, including product manifolds. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X]

theorem chart_presentation (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
    (p : X) (D : Opens X) (U : Opens D)
    (h : ∀ x ∈ U, x.val ∈ (chartAt E p).source) :
    Presentation (onOpen (manifold E D) U) (fun x => chartAt E p x.val.val) := by
  let e := chartAt E p

  let u (q : U) := e q.val.val
  let k (q : U) : e.source := ⟨q.val.val,h q.val q.property⟩
  have emb : Topology.IsOpenEmbedding k := by
    apply (e.open_source.isOpenEmbedding_subtypeVal.of_comp_iff k).mp
    exact D.isOpen.isOpenEmbedding_subtypeVal.comp U.isOpen.isOpenEmbedding_subtypeVal
  have he : Topology.IsOpenEmbedding u := e.isOpenEmbedding_restrict.comp emb
  refine ⟨he.isEmbedding,?_,?_,?_⟩
  · intro x
    refine ⟨0,fun _ _ => 0,fun _ => analyticAt_const,?_⟩
    filter_upwards [he.isOpen_range.mem_nhds (mem_range_self x)] with z hz
    exact ⟨fun _ _ => rfl,fun _ => hz⟩
  · intro V g hg
    let W := Open.up U V
    have hm : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ e e.source :=
      contMDiffOn_chart
    have hh : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g ∘ e) (ambientOpen D W) := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact (((contMDiffAt_iff_contDiffAt (n := ∞)).mpr (hg x hx).contDiffAt).comp x.val.val (f := e)
        (hm.contMDiffAt (e.open_source.mem_nhds (h x.val x.property)))).contMDiffWithinAt
    exact ⟨sectionOfFunction D W (g ∘ e) hh,fun _ => rfl⟩
  · intro x V hx a
    let W := Open.up U V
    let g := functionOfSection D W (E := E) a
    have hm : HolNear E g x.val.val :=
      holNear_section D W a _ ⟨_,(Open.up_mem U x).mpr hx,rfl⟩
    have hsrc : x.val.val ∈ e.source := h x.val x.property
    refine ⟨g ∘ e.symm,in_coordinates hsrc hm,Eventually.of_forall fun y hy => ?_⟩
    change _ = g (e.symm (e y.val.val))
    rw [e.left_inv (show y.val.val ∈ e.source from h y.val y.property)]
    exact (functionOfSection_value D W (E := E) a
      ⟨y.val,(Open.up_mem U y).mpr hy⟩).symm

theorem presentation_equiv {Y L : Type} [TopologicalSpace Y]
    [NormedAddCommGroup L] [NormedSpace ℂ L] {B : Functions Y}
    {u : Y → E} (h : Presentation B u) (e : E ≃L[ℂ] L) : Presentation B (e ∘ u) := by
  refine ⟨e.toHomeomorph.isEmbedding.comp h.embedding,?_,?_,?_⟩
  · intro x
    obtain ⟨n,g,hg,hz⟩ := h.analytic x
    refine ⟨n,fun i => g i ∘ e.symm,fun i =>
      (hg i).comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _),?_⟩
    have ht : Tendsto e.symm (𝓝 ((e ∘ u) x)) (𝓝 (u x)) := by
      simpa only [Function.comp_apply,e.symm_apply_apply] using e.symm.continuous.tendsto (e (u x))
    filter_upwards [ht.eventually hz] with z he
    simp only [Function.comp_apply]
    rw [← he]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,(e.symm_apply_apply _).symm⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,(congrArg e hy).trans (e.apply_symm_apply _)⟩
  · intro U g hg
    exact h.pull U (g ∘ e) (fun x hx => (hg x hx).comp_of_eq (e.analyticAt _) rfl)
  · intro x U hx a
    obtain ⟨g,hg,he⟩ := h.localRep x U hx a
    refine ⟨g ∘ e.symm,hg.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _),?_⟩
    simpa only [Function.comp_apply,e.symm_apply_apply] using he

theorem finite_model_embeddings (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
    (D : Opens X) : LocalEmbeddings (manifold E D) := by
  intro p
  let e := chartAt E p.val
  let U : Opens D := ⟨Subtype.val ⁻¹' e.source,e.open_source.preimage continuous_subtypeVal⟩
  refine ⟨U,mem_chart_source _ _,_,_,presentation_equiv
    (chart_presentation E p.val D U (fun _ hx => hx))
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv⟩

theorem finite_model_atlas (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
    (D : Opens X) : Atlas (manifold E D) := by
  let _ := ChartedSpace.locallyCompactSpace E D
  exact (finite_model_embeddings E D).atlas

end Oka.Grauert
