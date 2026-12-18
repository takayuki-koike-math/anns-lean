module

public import ANNS.ChapterIII.KernelOrbits
public import ANNS.ChapterIII.PshSmoothSigns

/-! # ANNS III.2.84. Rigidity of real functions with both signs plurisubharmonic. No differentiability is assumed. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Mollifier

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent Function TopologicalSpace
open scoped ENNReal Convolution

variable {n : ℕ} {U V : Set (H n)} {x y a : H n} {r s t : ℝ} {f g : H n → ℝ} {u : H n → WithBot ℝ}

open Hypersurface

theorem continuous_signs (hp : Psh U (Plane.ofReal f)) (hm : Psh U (Plane.ofReal (-f))) :
    ContinuousOn f U := by
  refine continuousOn_iff_lower_upperSemicontinuousOn.mpr ⟨?_,Plane.upper_iff.mp hp.upper⟩
  intro x hx b hb
  filter_upwards [Plane.upper_iff.mp hm.upper x hx (-b) (neg_lt_neg hb)] with y hy using
    neg_lt_neg_iff.mp hy

theorem smooth_dominates (hp : Psh U (Plane.ofReal f)) (hc : ContinuousOn f U)
    (hs : 0 < s) (hx : closedBall x s ⊆ U) : f x ≤ smooth s f x := by
  obtain ⟨b,hb⟩ := (isCompact_closedBall x s).bddBelow_image (hc.mono hx)
  have h : EqOn (cut b (Plane.ofReal f)) f (closedBall x s) := by
    intro y hy
    rw [cut_coeff (h := Plane.ofReal f) (a := f y) (x := y) rfl,
      max_eq_right (hb (mem_image_of_mem _ hy))]
  exact (h (mem_closedBall_self hs.le)).symm.le.trans
    ((center_le hp hs hx b).trans_eq (smooth_eqOn hs h))

theorem mean_fixed (hp : Psh U (Plane.ofReal f)) (hm : Psh U (Plane.ofReal (-f)))
    (hs : 0 < s) (hx : closedBall x s ⊆ U) : smooth s f x = f x := by
  have hc := continuous_signs hp hm
  apply le_antisymm _ (smooth_dominates hp hc hs hx)
  have h := smooth_dominates hm hc.neg hs hx
  rw [smooth_neg,Pi.neg_apply,Pi.neg_apply,neg_le_neg_iff] at h
  exact h

theorem smooth_of_signs (ho : IsOpen U) (hp : Psh U (Plane.ofReal f)) (hm : Psh U (Plane.ofReal (-f))) :
    ContDiffOn ℝ ∞ f U := by
  intro x hx
  obtain ⟨r,hr,hs⟩ := small_balls (ho.mem_nhds hx)
  have hk := isCompact_closedBall x r
  have hv := room_ball (s := r/2) (r := r/2) (t := r) x (by linarith)
  have hr' := half_pos hr
  have h := contDiff_room hv hk.measurableSet hr'
    (((continuous_signs hp hm).mono hs).integrableOn_compact hk)
  have he : EqOn f (smooth (r/2) f) (ball x (r/2)) :=
    fun _ hy ↦ (mean_fixed hp hm hr' ((hv _ hy).trans hs)).symm
  exact ((h.congr he).contDiffAt (ball_mem_nhds x hr')).contDiffWithinAt

theorem lemma_2_84 (ho : IsOpen U) :
    Pluriharmonic.On U (lift f) ↔ Psh U (Plane.ofReal f) ∧ Psh U (Plane.ofReal (-f)) := by
  constructor
  · intro h
    have hf : ContDiffOn ℝ 2 f U := fun x hx ↦
      (Complex.reCLM.contDiff.contDiffAt.comp x (h x hx).1).contDiffWithinAt
    exact (smooth_signs ho hf).mp h
  rintro ⟨hp,hm⟩
  exact (smooth_signs ho ((smooth_of_signs ho hp hm).of_le (by simp))).mpr ⟨hp,hm⟩

end ANNS.ChapterIII.Plurisubharmonic.Mollifier
