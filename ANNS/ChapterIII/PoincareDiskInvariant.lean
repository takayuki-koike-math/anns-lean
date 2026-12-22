module

public import ANNS.ChapterIII.RiemannMapInvolution

/-! # ANNS v1.2 p.516. Automorphisms preserve the disk coefficient -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.PoincareDescent

open ANNS.ChapterIII.Uniformization (unit inside center flip flip_zero flip_self flip_flip
  flip_mem flip_analytic denominator)


variable {a : ℂ} {f g : ℂ → ℂ}

def gap (z : ℂ) : ℝ := 1 - ‖z‖^2

theorem gap_pos (ha : a ∈ unit) : 0 < gap a := by
  unfold gap
  nlinarith [inside.mp ha, norm_nonneg a]

theorem norm_flip_zero (a : ℂ) : ‖deriv (flip a) 0‖ = |gap a| := by
  have ht : HasDerivAt (flip a) (-(gap a : ℂ)) 0 := by
    have e := ((hasDerivAt_id' (0:ℂ)).const_sub a).div
      (((hasDerivAt_id' (0:ℂ)).const_mul (conj a)).const_sub 1)
      (show 1 - conj a * (0:ℂ) ≠ 0 by simp)
    convert e using 1 <;> first | rfl | (unfold gap; rw [← Complex.normSq_eq_norm_sq,Complex.ofReal_sub,Complex.ofReal_one,Complex.normSq_eq_conj_mul_self]; ring)
  rw [ht.deriv,norm_neg,Complex.norm_real,Real.norm_eq_abs]

/-- Normalization at the source and the target, followed by Schwarz at zero. -/
theorem derivative_bound (hf : AnalyticOnNhd ℂ f unit) (hm : MapsTo f unit unit)
    (ha : a ∈ unit) : ‖deriv f a‖ * gap a ≤ gap (f a) := by
  let h := flip (f a) ∘ f ∘ flip a
  have h0 : h 0 = 0 := by simp [h,flip_zero,flip_self]
  have hd : AnalyticOnNhd ℂ h unit := fun z hz ↦
    (flip_analytic (hm ha) ((f ∘ flip a) z) (hm (flip_mem ha hz))).comp
      ((hf _ (flip_mem ha hz)).comp (flip_analytic ha _ hz))
  have hmap : MapsTo h unit unit := fun _ hz ↦ flip_mem (hm ha) (hm (flip_mem ha hz))
  have hs : ‖deriv h 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hd.differentiableOn
      (by rw [h0]; exact hmap.mono_right Metric.ball_subset_closedBall) zero_lt_one
  have he : f ∘ flip a =ᶠ[𝓝 (0:ℂ)] flip (f a) ∘ h := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    exact (flip_flip (hm ha) (hm (flip_mem ha hz))).symm
  have ed := he.deriv_eq
  rw [deriv_comp _ (by rw [flip_zero]; exact (hf a ha).differentiableAt)
      (flip_analytic ha _ center).differentiableAt,
    deriv_comp _ (by rw [h0]; exact (flip_analytic (hm ha) _ center).differentiableAt)
      (hd _ center).differentiableAt,flip_zero,h0] at ed
  have en := congrArg norm ed
  rw [norm_mul,norm_mul,norm_flip_zero,norm_flip_zero,abs_of_pos (gap_pos ha),
    abs_of_pos (gap_pos (hm ha))] at en
  rw [en]
  exact mul_le_of_le_one_right (gap_pos (hm ha)).le hs

theorem derivative_eq (hf : AnalyticOnNhd ℂ f unit) (hm : MapsTo f unit unit)
    (hg : AnalyticOnNhd ℂ g unit) (hn : MapsTo g unit unit)
    (hi : LeftInvOn g f unit) (ha : a ∈ unit) :
    ‖deriv f a‖ * gap a = gap (f a) := by
  refine le_antisymm (derivative_bound hf hm ha) ?_
  have he : g ∘ f =ᶠ[𝓝 a] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ha] with z hz
    exact hi hz
  have ed := he.deriv_eq
  rw [deriv_comp _ (hg _ (hm ha)).differentiableAt (hf _ ha).differentiableAt,deriv_id] at ed
  have em := congrArg norm ed
  rw [norm_mul,norm_one] at em
  have e := derivative_bound hg hn (hm ha)
  rw [hi ha] at e
  calc
    gap (f a) = ‖deriv g (f a)‖ * ‖deriv f a‖ * gap (f a) := by rw [em,one_mul]
    _ = ‖deriv f a‖ * (‖deriv g (f a)‖ * gap (f a)) := by ring
    _ ≤ ‖deriv f a‖ * gap a := mul_le_mul_of_nonneg_left e (norm_nonneg _)

end ANNS.ChapterIII.ComplexGeometry.PoincareDescent
