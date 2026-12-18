module

public import ANNS.ChapterIII.PshBallFinite

/-! # ANNS III.2.82. Propagation by overlapping balls as in I.9.4. Local L¹ and the polar locus. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U V : Set E} {f g : E → WithBot ℝ} {u v : E → ℝ} {x y a : E} {r b : ℝ}

variable {z : E}

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
theorem dense_finite {V : Set E} (hV : IsOpen V)
    (h : ∀ᵐ x ∂μ.restrict V,f x ≠ ⊥) :
    V ⊆ closure {x | f x ≠ ⊥} := by
  have hd := Measure.dense_of_ae ((ae_restrict_iff' hV.measurableSet).mp h)
  intro x hx
  rw [_root_.mem_closure_iff]
  intro W ho hw
  obtain ⟨y,⟨hw',hv⟩,hy⟩ := _root_.mem_closure_iff.mp (hd x) _ (ho.inter hV) ⟨hw,hx⟩
  exact ⟨y,hw',hy hv⟩

theorem Psh.local_ball (μ : Measure E) [μ.IsAddHaarMeasure] (hu : Psh U f) (hU : IsOpen U)
    (hz : z ∈ U) (hf : z ∈ closure {x | f x ≠ ⊥}) :
    ∃ V ∈ 𝓝 z,IsOpen V ∧ (∀ᵐ x ∂μ.restrict V,f x ≠ ⊥) ∧ IntegrableOn (realValue f) V μ := by
  obtain ⟨r,hr,hs⟩ := small_balls (hU.mem_nhds hz)
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hf (r/2) (by positivity)
  have he : closedBall y (r/2) ⊆ closedBall z r := by
    intro x hx
    rw [mem_closedBall]
    rw [dist_comm] at hd
    linarith [mem_closedBall.mp hx,dist_triangle x y z]
  obtain ⟨ha,hi,_⟩ := hu.finite_ball μ (he.trans hs) hy
  exact ⟨_,isOpen_ball.mem_nhds (mem_ball.mpr hd),isOpen_ball,ha,hi⟩

theorem Psh.dense (μ : Measure E) [μ.IsAddHaarMeasure] (hu : Psh U f) (hU : IsOpen U)
    (hc : IsPreconnected U) (hne : ∃ x ∈ U,f x ≠ ⊥) : U ⊆ closure {x | f x ≠ ⊥} := by
  let F := {x | f x ≠ ⊥}
  have H : ∀ x ∈ closure F,x ∈ U → x ∈ interior (closure F) := by
    intro x hx h
    obtain ⟨V,hV,ho,ha,_⟩ := hu.local_ball μ hU h hx
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset hV (dense_finite ho ha))
  obtain ⟨x,hx,hf⟩ := hne
  apply Subset.trans _ (interior_subset (s := closure F))
  refine hc.subset_of_closure_inter_subset isOpen_interior ⟨x,hx,H x (subset_closure hf) hx⟩ ?_
  rintro y ⟨hy,hy'⟩
  exact H y (closure_minimal interior_subset isClosed_closure hy) hy'

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem ae_from_local {p : E → Prop} (h : ∀ x ∈ U,∃ V ∈ 𝓝 x,∀ᵐ y ∂μ.restrict V,p y) :
    ∀ᵐ y ∂μ.restrict U,p y := by
  let := FiniteDimensional.proper ℂ E
  choose! V hV ha using h
  obtain ⟨t,ht,htU,hs⟩ := (show IsLindelof U from IsLindelof.of_coe).elim_nhds_subcover V hV
  exact ae_restrict_of_ae_restrict_of_subset hs ((ae_restrict_biUnion_iff V ht p).mpr
    (fun i hi ↦ ha i (htU i hi)))

theorem proposition_2_82_L1 (μ : Measure E) [μ.IsAddHaarMeasure] (hU : IsOpen U) (hc : IsPreconnected U) (hu : Psh U f)
    (hne : ∃ x ∈ U,f x ≠ ⊥) :
    LocallyIntegrableOn (realValue f) U μ ∧ (∀ᵐ z ∂μ.restrict U,f z ≠ ⊥) ∧
      interior {z | z ∈ U ∧ f z = ⊥} = ∅ := by
  have h (x : E) (hx : x ∈ U) := hu.local_ball μ hU hx (hu.dense μ hU hc hne hx)
  have he : ∀ᵐ z ∂μ.restrict U,f z ≠ ⊥ := by
    apply ae_from_local
    intro x hx
    obtain ⟨V,hV,_,ha,_⟩ := h x hx
    exact ⟨V,hV,ha⟩
  refine ⟨?_,he,Measure.interior_eq_empty_of_null (μ := μ) ?_⟩
  · intro x hx
    obtain ⟨V,hV,_,_,hi⟩ := h x hx
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,hi⟩
  · have hn := (ae_restrict_iff' hU.measurableSet).mp he
    simpa [ae_iff] using hn

end ANNS.ChapterIII.Plurisubharmonic
