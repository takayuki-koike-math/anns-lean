module

public import ANNS.ChapterI.SubmeanArea
public import ANNS.ChapterI.SubmeanMonotone
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # ANNS Lemma I.9.4 · local integrability and the pole locus
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

theorem SubharmonicOn.finite_disk (hu : SubharmonicOn u U)
    (hs : closedBall c R ⊆ U) (hc : u c ≠ ⊥) :
    (∀ᵐ x ∂volume.restrict (ball c R),u x ≠ ⊥) ∧ IntegrableOn (realPart u) (ball c R) ∧
      volume.real (ball c R) * realPart u c ≤ ∫ z in ball c R,realPart u z := by
  have hclip (b : ℝ) : realPart u c ≤ clip b u c := by
    obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hc
    simp [realPart,clip,← ha]
  have h (n : ℕ) := (mul_le_mul_of_nonneg_left (hclip (-(n:ℝ))) measureReal_nonneg).trans
    (hu.area_clip hs _)
  simpa [IntegrableOn] using remove_floor (μ := volume.restrict (ball c R)) (T := id)
    (p := fun _ ↦ 1) (u := u) (Eventually.of_forall fun _ ↦ zero_lt_one)
    (fun n ↦ by simpa [IntegrableOn] using clipped_integrable (hu.upper.mono hs) (-(n:ℝ)))
    (volume.real (ball c R) * realPart u c) (fun n ↦ by simpa using h n)

theorem formula_57 (hu : SubharmonicOn u U) (hs : closedBall c R ⊆ U)
    (hc : u c ≠ ⊥) (hR : 0 < R) :
    realPart u c ≤ (π * R^2)⁻¹ * ∫ z in ball c R,realPart u z := by
  rw [le_inv_mul_iff₀ (by positivity)]
  simpa [area c hR.le] using (hu.finite_disk hs hc).2.2

theorem dense_finite {V : Set ℂ} (hV : IsOpen V)
    (h : ∀ᵐ x ∂volume.restrict V,u x ≠ ⊥) :
    V ⊆ closure {x | u x ≠ ⊥} := by
  have hd := Measure.dense_of_ae ((ae_restrict_iff' hV.measurableSet).mp h)
  intro x hx
  rw [_root_.mem_closure_iff]
  intro W ho hw
  obtain ⟨y,⟨hw',hv⟩,hy⟩ := _root_.mem_closure_iff.mp (hd x) _ (ho.inter hV) ⟨hw,hx⟩
  exact ⟨y,hw',hy hv⟩

theorem SubharmonicOn.local_disk (hu : SubharmonicOn u U) (hU : IsOpen U)
    (hz : z ∈ U) (hf : z ∈ closure {x | u x ≠ ⊥}) :
    ∃ V ∈ 𝓝 z,IsOpen V ∧ (∀ᵐ x ∂volume.restrict V,u x ≠ ⊥) ∧ IntegrableOn (realPart u) V := by
  obtain ⟨r,hr,hs⟩ := (small_discs (hU.mem_nhds hz)).exists
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hf (r/2) (by positivity)
  have he : closedBall y (r/2) ⊆ closedBall z r := by
    intro x hx
    rw [mem_closedBall]
    rw [dist_comm] at hd
    linarith [mem_closedBall.mp hx,dist_triangle x y z]
  obtain ⟨ha,hi,_⟩ := hu.finite_disk (he.trans hs) hy
  exact ⟨_,isOpen_ball.mem_nhds (mem_ball.mpr hd),isOpen_ball,ha,hi⟩

theorem SubharmonicOn.dense (hu : SubharmonicOn u U) (hU : IsOpen U)
    (hc : IsPreconnected U) (hne : ∃ x ∈ U,u x ≠ ⊥) : U ⊆ closure {x | u x ≠ ⊥} := by
  let F := {x | u x ≠ ⊥}
  have H : ∀ x ∈ closure F,x ∈ U → x ∈ interior (closure F) := by
    intro x hx h
    obtain ⟨V,hV,ho,ha,_⟩ := hu.local_disk hU h hx
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset hV (dense_finite ho ha))
  obtain ⟨x,hx,hf⟩ := hne
  apply Subset.trans _ (interior_subset (s := closure F))
  refine hc.subset_of_closure_inter_subset isOpen_interior ⟨x,hx,H x (subset_closure hf) hx⟩ ?_
  rintro y ⟨hy,hy'⟩
  exact H y (closure_minimal interior_subset isClosed_closure hy) hy'

theorem ae_from_local {p : ℂ → Prop} (h : ∀ x ∈ U,∃ V ∈ 𝓝 x,∀ᵐ y ∂volume.restrict V,p y) :
    ∀ᵐ y ∂volume.restrict U,p y := by
  choose! V hV ha using h
  obtain ⟨t,ht,htU,hs⟩ := (show IsLindelof U from IsLindelof.of_coe).elim_nhds_subcover V hV
  exact ae_restrict_of_ae_restrict_of_subset hs ((ae_restrict_biUnion_iff V ht p).mpr
    (fun i hi ↦ ha i (htU i hi)))

theorem lemma_I_9_4 (hU : IsOpen U) (hc : IsPreconnected U) (hu : SubharmonicOn u U)
    (hne : ∃ x ∈ U,u x ≠ ⊥) :
    LocallyIntegrableOn (realPart u) U ∧ (∀ᵐ z ∂volume.restrict U,u z ≠ ⊥) ∧
      interior {z | z ∈ U ∧ u z = ⊥} = ∅ := by
  have h (x : ℂ) (hx : x ∈ U) := hu.local_disk hU hx (hu.dense hU hc hne hx)
  have he : ∀ᵐ z ∂volume.restrict U,u z ≠ ⊥ := by
    apply ae_from_local
    intro x hx
    obtain ⟨V,hV,_,ha,_⟩ := h x hx
    exact ⟨V,hV,ha⟩
  refine ⟨?_,he,Measure.interior_eq_empty_of_null (μ := volume) ?_⟩
  · intro x hx
    obtain ⟨V,hV,_,_,hi⟩ := h x hx
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,hi⟩
  · have hn := (ae_restrict_iff' hU.measurableSet).mp he
    simpa [ae_iff] using hn

end ANNS.OneVariable
