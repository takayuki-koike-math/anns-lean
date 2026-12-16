module

public import Oka.ManifoldAtlas

/-! The Stein and Montel hypotheses on every open in every finite-dimensional normed complex vector space, with arbitrary finite index sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Poly
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Metric Montel
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (D : Opens E)


theorem embeddings : LocalEmbeddings (manifold E D) := by
  let U : Opens D := ⊤
  let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let u (x : U) := e x.val.val
  have h : Topology.IsOpenEmbedding u := e.toHomeomorph.isOpenEmbedding.comp
    (D.isOpen.isOpenEmbedding_subtypeVal.comp U.isOpen.isOpenEmbedding_subtypeVal)
  intro p
  refine ⟨U,trivial,Module.finrank ℂ E,u,h.isEmbedding,?_,?_,?_⟩
  · intro x
    refine ⟨0,fun _ _ => 0,fun _ => analyticAt_const,?_⟩
    filter_upwards [h.isOpen_range.mem_nhds (mem_range_self x)] with z hz
    exact ⟨fun _ _ => rfl,fun _ => hz⟩
  · intro V g hg
    refine ⟨sectionOfAnalytic D (Open.up U V) (g ∘ e) ?_,fun _ => rfl⟩
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact (show AnalyticAt ℂ g (e x.val.val) from hg x hx).comp (e.analyticAt x.val.val)
  · intro x V hx s
    let W := Open.up U V
    let g := functionOfSection D W (E := E) s
    have hg : AnalyticAt ℂ g x.val.val :=
      functionOfSection_analytic D W s _ ⟨_,(Open.up_mem U x).mpr hx,rfl⟩
    refine ⟨g ∘ e.symm,hg.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _),
      Eventually.of_forall fun y hy => ?_⟩
    change _ = g (e.symm (e y.val.val))
    rw [e.symm_apply_apply]
    exact (functionOfSection_value D W (E := E) s ⟨y.val,(Open.up_mem U y).mpr hy⟩).symm

theorem atlas : Atlas (manifold E D) := by
  let _ := D.isOpen.locallyCompactSpace
  exact (embeddings D).atlas

theorem smooth : Smooth (manifold E D) := by
  intro U
  let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let j (x : U) := x.val.val
  have hj : Topology.IsOpenEmbedding j :=
    D.isOpen.isOpenEmbedding_subtypeVal.comp U.isOpen.isOpenEmbedding_subtypeVal
  let t (p : U) (z : Fin (Module.finrank ℂ E) → ℂ) := j p + e.symm z
  have ht (p : U) : Continuous (t p) := continuous_const.add e.symm.continuous
  have h0 (p : U) : t p 0 = j p := by simp [t]
  choose r hr hs using fun p => Metric.mem_nhds_iff.mp
    ((ht p).continuousAt.preimage_mem_nhds (hj.isOpen_range.mem_nhds
      (show t p 0 ∈ range j by rw [h0]; exact mem_range_self p)))
  let φ (p : U) := Function.extend j id (fun _ => p) ∘ t p
  have left (p : U) {z} (x : U) (h : t p z = j x) : φ p z = x := by
    unfold φ
    rw [Function.comp_apply,h]
    exact hj.injective.extend_apply _ _ _
  have right (p : U) {z} (h : z ∈ ball 0 (r p)) : j (φ p z) = t p z := by
    obtain ⟨x,hx⟩ := hs p h
    rw [left p x hx.symm,hx]
  refine ⟨⟨fun _ => Module.finrank ℂ E,r,hr,φ,fun p => left p p (h0 p),?_,?_,?_,?_⟩⟩
  · intro p
    apply hj.isInducing.continuousOn_iff.mpr
    exact (ht p).continuousOn.congr (fun _ hz => right p hz)
  · intro p s h
    have h' : ∀ᶠ z in 𝓝 0, φ p z ∈ s := h
    have hc : Tendsto (fun x => e (j x - j p)) (𝓝 p) (𝓝 0) := by
      simpa [Function.comp_def] using (e.continuous.comp (hj.continuous.sub (continuous_const (y := j p)))).tendsto p
    filter_upwards [hc.eventually h'] with x hx
    rwa [left p x (by simp [t])] at hx
  · intro s p
    have he : EqOn (value (manifold E D) U s ∘ φ p)
        (functionOfSection D U (E := E) s ∘ t p) (ball 0 (r p)) := by
      intro z hz
      rw [Function.comp_apply,Function.comp_apply,← right p hz]
      exact (functionOfSection_value D U s (φ p z)).symm
    apply DifferentiableOn.congr _ he
    apply AnalyticOnNhd.differentiableOn
    intro z hz
    obtain ⟨x,hx⟩ := hs p hz
    have hm : t p z ∈ ambientOpen D U := by rw [← hx]; exact ⟨x.val,x.property,rfl⟩
    exact (functionOfSection_analytic D U s _ hm).comp (analyticAt_const.add (e.symm.analyticAt _))
  · intro g hg
    let w := Function.extend j g (fun _ => 0)
    have hw (x : U) : w (j x) = g x := hj.injective.extend_apply _ _ _
    refine ⟨sectionOfAnalytic D U w ?_,funext hw⟩
    rintro _ ⟨x,hx,rfl⟩
    let p : U := ⟨x,hx⟩
    let u (y : E) := e (y - j p)
    have hu : AnalyticAt ℂ u (j p) := (e.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    apply ((hg p).comp_of_eq hu (by simp [u])).congr
    filter_upwards [hj.isOpen_range.mem_nhds (mem_range_self p)] with y hy
    obtain ⟨v,rfl⟩ := hy
    simp only [Function.comp_apply,hw,left p (z := u (j v)) v (by simp [t,u])]

end Oka.Grauert.Poly
