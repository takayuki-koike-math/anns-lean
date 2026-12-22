module

public import ANNSUedaBridge.TransferAttracting

/-! # ANNS III.3.12. Dilation of a disk map near the unit multiplier. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Transfer
variable {r R δ s : ℝ} {a b c z w : ℂ} {f g : ℂ → ℂ} {n m : ℕ}


def damp (f : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ := t * f z
@[simp] theorem damp_one (f : ℂ → ℂ) : damp f 1 = f := by ext; simp [damp]
theorem Disk.damp_deriv (d : Disk f R) (t : ℝ) (hz : z ∈ ball 0 R) :
    deriv (damp f t) z = t * deriv f z :=
  ((d.analytic z (ball_subset_closedBall hz)).differentiableAt.hasDerivAt.const_mul
    (t : ℂ)).deriv

/-- On an entire final interval of damping factors the strict boundary
inequality and critical point condition persist. -/
theorem Disk.damped (d : Disk f R) :
    ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t ∧ t < 1 ∧ Disk (damp f t) R := by
  have hn : (sphere (0 : ℂ) R).Nonempty :=
    ⟨R,by simp [Real.norm_eq_abs,d.pos.le]⟩
  obtain ⟨p,hp,hmin⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMinOn hn
    (d.analytic.continuousOn.norm.mono sphere_subset_closedBall)
  have hp' : R < 1 * ‖f p‖ := by
    rw [one_mul]
    exact d.boundary p (mem_sphere_zero_iff_norm.mp hp)
  have hb : ∀ᶠ t : ℝ in 𝓝 1, R < t * ‖f p‖ :=
    (continuousAt_id.mul continuousAt_const).eventually (lt_mem_nhds hp')
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,
    (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with t ht ht0 ht1
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  refine ⟨ht0,ht1,d.pos,fun z hz => analyticAt_const.mul (d.analytic z hz),
    by simp [damp,d.zero],?_,?_⟩
  · intro z hz
    rw [damp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
    exact ht.trans_le (mul_le_mul_of_nonneg_left (hmin (mem_sphere_zero_iff_norm.mpr hz)) ht0.le)
  · intro z hz w hw h₁ h₂
    rw [d.damp_deriv t hz] at h₁
    rw [d.damp_deriv t hw] at h₂
    exact d.unique z hz w hw ((mul_eq_zero.mp h₁).resolve_left ht')
      ((mul_eq_zero.mp h₂).resolve_left ht')

end Transfer
end
end ANNS.ChapterIII.Dynamics
