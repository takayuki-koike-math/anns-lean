module

public import ANNS.ChapterIII.PshDecreasing

/-! # ANNS III.2.80. Decreasing limits, local character and equality on an open set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Set E} {f g : E → WithBot ℝ} {x a v : E} {z : ℂ} {r : ℝ} {n : ℕ}

theorem decreasing {F : ℕ → E → WithBot ℝ} (ho : IsOpen U)
    (hf : ∀ n, Psh U (F n)) (hm : ∀ y ∈ U, Antitone (fun n ↦ F n y)) :
    Psh U (fun y ↦ ⨅ n, F n y) := by
  refine ⟨Slice.upper_inf fun n ↦ (hf n).upper,fun a v hv ↦ ?_⟩
  exact Slice.decreasing (ho.preimage (line_cont a v)) (fun n ↦ (hf n).slice a v hv)
    (fun z hz ↦ hm _ hz)

theorem locality (h : ∀ x ∈ U, ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ Psh W f) : Psh U f := by
  have hu : UpperSemicontinuousOn f U := by
    intro x hx b hb
    obtain ⟨W,ho,hw,hf⟩ := h x hx
    have hh := hf.upper x hw b hb
    rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hw)] at hh
    exact hh.filter_mono nhdsWithin_le_nhds
  refine ⟨hu,fun a v hv ↦ ⟨hu.comp (line_cont _ _).continuousOn (fun _ h ↦ h),?_⟩⟩
  intro z hz
  obtain ⟨_,_,hw,hf⟩ := h _ hz
  exact (hf.slice a v hv).mean z hw

theorem Psh.congr (hf : Psh U f) (ho : IsOpen U) (he : EqOn f g U) : Psh U g := by
  apply (disk_iff ho).mpr
  constructor
  · intro z hz b hb
    rw [← he hz] at hb
    filter_upwards [hf.upper z hz b hb,self_mem_nhdsWithin] with y hy hy'
    rwa [← he hy']
  intro a v hv r hr hs b
  have hm : a ∈ U := by
    rw [← line_zero a v]
    exact hs (mem_closedBall_self hr.le)
  rw [← he hm]
  apply (hf.disk a v hv r hr hs b).trans_eq
  apply congrArg (fun x : ℝ ↦ (x : WithBot ℝ))
  apply circleAverage_congr_sphere
  rw [abs_of_pos hr]
  intro z hz
  simp only [clip,Function.comp_apply,he (hs (sphere_subset_closedBall hz))]

theorem discrete [Subsingleton E] (f : E → WithBot ℝ) (U : Set E) : Psh U f :=
  ⟨fun _ _ _ h ↦ Eventually.of_forall fun y ↦ (Subsingleton.elim _ y) ▸ h,
    fun _ v hv ↦ (hv (Subsingleton.elim v 0)).elim⟩

end ANNS.ChapterIII.Plurisubharmonic
