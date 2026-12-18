module

public import ANNS.ChapterIII.TripleAnnulus

/-! # ANNS III.2.92. Global ambient extensions, including the origin, without the singular disk criterion. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.TriplePoint

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical


open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic Strict

variable {z x y v : H 2} {t r δ : ℝ}

theorem potential_scale (t : ℝ) (hr : 0 < r) (z : H 2) :
    potential t ((r:ℂ) • z) = r * potential t z := by
  rw [potential_apply,barrier_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    trace_smul,potential_apply,mul_add,mul_left_comm t]

theorem window_dilate (hr : 0 < r) (h : window t ((r:ℂ) • x)) : window t x := by
  obtain ⟨D,ho,hd,hp⟩ := h
  let F : H 2 → H 2 := fun z ↦ (r:ℂ) • z
  have hf (z) : AnalyticAt ℂ F z := (show AnalyticAt ℂ (fun _ : H 2 ↦ (r:ℂ)) z from analyticAt_const).smul analyticAt_id
  have hw := ho.preimage (continuous_iff_continuousAt.mpr fun z ↦ (hf z).continuousAt)
  have hq := proposition_2_83 hp ho hw (fun y _ ↦ hf y) (fun _ hy ↦ hy)
  refine ⟨_,hw,hd,((hq.scale_pos (inv_pos.mpr hr) hw).congr hw ?_)⟩
  intro y _
  simp only [Function.comp_apply,Plane.ofReal,F,potential_scale t hr,scale,
    WithBot.map_coe,inv_mul_cancel_left₀ hr.ne']

theorem uniform_window :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ x : H 2, x ≠ 0 → window t x := by
  obtain ⟨d,hd,h⟩ := annulus
  refine ⟨d,hd,fun t ht x hx ↦ ?_⟩
  have hn := norm_pos_iff.mpr hx
  apply window_dilate (inv_pos.mpr hn)
  apply h t ht
  rw [mem_sphere,dist_zero_right,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']

theorem potential_psh :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → Psh univ (Plane.ofReal (potential t)) := by
  obtain ⟨d,hd,h⟩ := uniform_window
  refine ⟨d,hd,fun t ht ↦ ?_⟩
  have hc : Continuous (potential t) := barrier_cont.add (continuous_const.mul trace_cont)
  apply of_slice_support isOpen_univ (Plane.upper_iff.mpr hc.continuousOn.upperSemicontinuousOn)
  intro x _ v _
  by_cases hx : x = 0
  · subst x
    refine ⟨univ,isOpen_univ,mem_univ _,_,supporting_psh (t * cutoff v),?_,?_⟩
    · simp [Plane.ofReal,supporting,potential_apply,barrier_vanish poly_zero,trace_zero]
    intro w _
    apply WithBot.coe_le_coe.mpr
    rw [line,zero_add,potential_apply,trace_ray,supporting,mul_assoc]
    exact le_add_of_nonneg_left (barrier_nonneg _)
  obtain ⟨D,ho,hx',hp⟩ := h t ht x hx
  exact ⟨D,ho,hx',_,hp,rfl,fun _ _ ↦ le_rfl⟩

end ANNS.ChapterIII.Plurisubharmonic.TriplePoint
