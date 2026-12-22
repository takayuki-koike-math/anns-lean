module

public import ANNS.ChapterIII.PerezDiskUniqueness

/-! # ANNS III.3.23(i). The image and normalization determine the exterior map -/

@[expose] public section
noncomputable section

open Set Metric
namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {A B : ℂ → ℂ}

private theorem inv_mem_ext {t : ℂ} (ht : t ∈ (ball (0 : ℂ) 1)) (nt : t ≠ 0) : t⁻¹ ∈ {z : ℂ | 1 < ‖z‖} := by
  rw [mem_ball, dist_zero_right] at ht
  change 1 < ‖t⁻¹‖
  rw [norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.mpr nt)).mpr ht

private theorem inv_mem_disk {z : ℂ} (hz : z ∈ {z : ℂ | 1 < ‖z‖}) : z⁻¹ ∈ (ball (0 : ℂ) 1) := by
  rw [mem_ball, dist_zero_right, norm_inv]
  exact inv_lt_one_of_one_lt₀ hz

private theorem reciprocal_eval (A : ℂ → ℂ) (t : ℂ) :
    t / A t = (t⁻¹ * A (t⁻¹)⁻¹)⁻¹ := by
  simp [div_eq_mul_inv, mul_comm]

private theorem reciprocal_range (A : ℂ → ℂ) :
    (fun t => t / A t) '' (ball (0 : ℂ) 1) =
      insert 0 ((fun w : ℂ => w⁻¹) '' ((fun z => z * A z⁻¹) '' {z : ℂ | 1 < ‖z‖})) := by
  ext v
  constructor
  · rintro ⟨t,ht,rfl⟩
    by_cases hn : t = 0
    · simp [hn]
    exact Or.inr ⟨_,⟨_,inv_mem_ext ht hn,rfl⟩,(reciprocal_eval A t).symm⟩
  · rintro (rfl | ⟨_,⟨z,hz,rfl⟩,rfl⟩)
    · exact ⟨0,mem_ball_self zero_lt_one,zero_div _⟩
    exact ⟨z⁻¹,inv_mem_disk hz,by simp only [reciprocal_eval A z⁻¹,inv_inv]⟩

private theorem reciprocal_setup
    (ha : AnalyticOnNhd ℂ A (ball (0 : ℂ) 1)) (hna : A 0 ≠ 0)
    (hi : InjOn (fun z => z * A z⁻¹) {z : ℂ | 1 < ‖z‖})
    (hz : (0 : ℂ) ∉ (fun z => z * A z⁻¹) '' {z : ℂ | 1 < ‖z‖}) :
    AnalyticOnNhd ℂ (fun t => t / A t) (ball (0 : ℂ) 1) ∧
    InjOn (fun t => t / A t) (ball (0 : ℂ) 1) ∧ deriv (fun t => t / A t) 0 = (A 0)⁻¹ := by
  have unit (t : ℂ) (ht : t ∈ (ball (0 : ℂ) 1)) : A t ≠ 0 := by
    by_cases hn : t = 0
    · exact hn.symm ▸ hna
    intro h
    exact hz ⟨_,inv_mem_ext ht hn,by simp [h]⟩
  refine ⟨fun t ht => analyticAt_id.div (ha _ ht) (unit t ht),?_,?_⟩
  · intro t ht u hu e
    change t / A t = u / A u at e
    by_cases nt : t = 0
    · rw [nt,zero_div] at e
      exact nt.trans ((div_eq_zero_iff.mp e.symm).resolve_right (unit u hu)).symm
    by_cases nu : u = 0
    · rw [nu,zero_div] at e
      exact ((div_eq_zero_iff.mp e).resolve_right (unit t ht)).trans nu.symm
    rw [reciprocal_eval,reciprocal_eval A u, inv_inj] at e
    exact inv_inj.mp (hi (inv_mem_ext ht nt) (inv_mem_ext hu nu) e)
  · have der := (hasDerivAt_id' (0 : ℂ)).div
      (ha 0 (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt hna
    refine der.deriv.trans ?_
    field_simp
    ring

/-- In the coordinates of `exterior_subsequence_onto`, positivity of the leading
coefficients is enough. Their equality follows from the common image. -/
theorem normalized_exterior_unique
    (ha : AnalyticOnNhd ℂ A (ball (0 : ℂ) 1)) (hb : AnalyticOnNhd ℂ B (ball (0 : ℂ) 1))
    (hi : InjOn (fun z => z * A z⁻¹) {z : ℂ | 1 < ‖z‖}) (hj : InjOn (fun z => z * B z⁻¹) {z : ℂ | 1 < ‖z‖})
    (hz : (0 : ℂ) ∉ (fun z => z * A z⁻¹) '' {z : ℂ | 1 < ‖z‖})
    (hs : (fun z => z * A z⁻¹) '' {z : ℂ | 1 < ‖z‖} = (fun z => z * B z⁻¹) '' {z : ℂ | 1 < ‖z‖})
    {a b : ℝ} (pa : 0 < a) (pb : 0 < b)
    (ea : A 0 = (a : ℂ)) (eb : B 0 = (b : ℂ)) :
    EqOn A B (ball (0 : ℂ) 1) ∧ EqOn (fun z => z * A z⁻¹) (fun z => z * B z⁻¹) {z : ℂ | 1 < ‖z‖} := by
  obtain ⟨fa,ia,da⟩ := reciprocal_setup ha
    (ea.symm ▸ Complex.ofReal_ne_zero.mpr pa.ne') hi hz
  obtain ⟨fb,ib,db⟩ := reciprocal_setup hb
    (eb.symm ▸ Complex.ofReal_ne_zero.mpr pb.ne') hj (hs ▸ hz)
  rw [ea,← Complex.ofReal_inv] at da
  rw [eb,← Complex.ofReal_inv] at db
  have h := normalized_disk_unique fa fb ia ib (by simp)
    (by rw [reciprocal_range,reciprocal_range,hs]) (inv_pos.mpr pa) (inv_pos.mpr pb) da db
  have he : EqOn A B (ball (0 : ℂ) 1) := by
    intro z hz'
    by_cases h0 : z = 0
    · have ed := Filter.EventuallyEq.deriv_eq
        ((isOpen_ball.eventually_mem (mem_ball_self zero_lt_one : (0 : ℂ) ∈ (ball (0 : ℂ) 1))).mono
          fun _ hmem => h hmem)
      rw [da,db,Complex.ofReal_inv,Complex.ofReal_inv,inv_inj] at ed
      rwa [h0,ea,eb]
    have hd : z / A z = z / B z := h hz'
    rw [div_eq_mul_inv,div_eq_mul_inv] at hd
    exact inv_inj.mp (mul_left_cancel₀ h0 hd)
  exact ⟨he,fun z hz' => congrArg (z * ·) (he (inv_mem_disk hz'))⟩

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
