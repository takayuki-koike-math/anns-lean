module

public import ANNSUeda.Suspension.ParameterInterval
public import ANNSUeda.Suspension.NormalizedLift

/-! # ANNS IV.7. Moving an average of a holomorphic function along the base. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open MeasureTheory

def horizontal (F : ℂ → ℂ) (z : ℂ) := ∫ t : ℝ in 0..1,F (z+t)

theorem horizontal_has {F : ℂ → ℂ} {z : ℂ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℂ 1 F (z+t)) :
    HasDerivAt (horizontal F) (F (z+1) - F z) z := by
  let G := fun u : ℂ × ℂ => F (u.1+u.2)
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℂ 1 G (z,t) :=
    (h t ht).comp (z,(t:ℂ)) (f := fun p : ℂ × ℂ => p.1+p.2) (contDiffAt_fst.add contDiffAt_snd)
  obtain ⟨hi,hd⟩ := avg_has hc
  have hv (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => F (z+s)) (dFirst G (z,t)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hf := ((h t ht).differentiableAt (by simp)).hasDerivAt
    have hl : HasDerivAt (fun y : ℂ => F (y+t)) (deriv F (z+t)) z := by
      have hh := hf.comp z ((hasDerivAt_id' z).add_const (t:ℂ))
      rw [mul_one] at hh
      exact hh
    have hr : HasDerivAt (fun y : ℂ => F (z+y)) (deriv F (z+t)) (t:ℂ) := by
      have hh := hf.comp (t:ℂ) ((hasDerivAt_id' (t:ℂ)).const_add z)
      rw [mul_one] at hh
      exact hh
    rw [(dFirst_has (hc t ht)).unique hl]
    exact hr.comp_ofReal
  have he : avg (dFirst G) z = F (z+1) - F z := by
    simpa only [avg,Complex.ofReal_one,Complex.ofReal_zero,add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hv hi
  rw [he] at hd
  exact hd

theorem move_horizontal {F : ℂ → ℂ} {τ : ℂ}
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,ContDiffAt ℂ 1 F (s*τ+t))
    (hp : ∀ s ∈ Icc (0:ℝ) 1,F (s*τ+1) = F (s*τ)) :
    horizontal F τ = horizontal F 0 := by
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => horizontal F (s*τ)) 0 t := by
    rw [uIcc_of_le zero_le_one] at ht
    have h' := horizontal_has (h t ht)
    rw [hp t ht,sub_self] at h'
    have e := h'.comp (t:ℂ) ((hasDerivAt_id' (t:ℂ)).mul_const τ)
    have eq := e.comp_ofReal
    rw [zero_mul] at eq
    exact eq
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_const (c := (0:ℂ)))
  apply sub_eq_zero.mp
  simpa using he.symm

end
end ANNS.ChapterIV.Suspension
