module

public import ANNS.ChapterI.CompactPencilSpectrum

/-! # ANNS I.8.34 — sharp lower bound from the complement estimate

With estimate constant C the whole complex spectrum is contained in the
real ray starting at 1/C. The proof includes absence of residual and
continuous spectrum at every finite point via the compact alternative.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology
open scoped ComplexOrder

namespace ANNS.BanachPencil

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : V ≃L[ℂ] H) (j : V →L[ℂ] H)

theorem domainSpectrum_lower (hc : IsCompactOperator j)
    (hp : ∀ v, 0 ≤ inner ℂ (j v) (T v)) {C : ℝ} (hC : 0 < C)
    (he : ∀ v, ‖j v‖ ≤ C * ‖T v‖) :
    domainSpectrum T j ⊆ Complex.ofReal '' Ici C⁻¹ := by
  intro z hz
  obtain ⟨v,hv,h⟩ := (domainSpectrum_iff T j hc z).mp hz
  have hj : j v ≠ 0 := by
    intro h₀
    rw [h₀,smul_zero] at h
    exact hv (T.injective (h.trans (map_zero T).symm))
  have hn := norm_pos_iff.mpr hj
  have h₂ : 0 < ‖j v‖ ^ 2 := by positivity
  have hr := hp v
  rw [h,inner_smul_right,inner_self_eq_norm_sq_to_K,Complex.nonneg_iff] at hr
  simp only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add] at hr
  have hi : 0 = z.im := ((mul_eq_zero.mp hr.2.symm).resolve_right h₂.ne').symm
  have hz' := Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_left hr.1 h₂,hi⟩
  refine ⟨‖z‖,?_,Complex.norm_of_nonneg' hz'⟩
  have hb := he v
  rw [h,norm_smul,← mul_assoc] at hb
  rw [mem_Ici,inv_le_iff_one_le_mul₀ hC]
  exact le_of_mul_le_mul_right (by rwa [one_mul,mul_comm ‖z‖ C]) hn

theorem domainResolvent_off_ray (hc : IsCompactOperator j)
    (hp : ∀ v, 0 ≤ inner ℂ (j v) (T v)) {C : ℝ} (hC : 0 < C)
    (he : ∀ v, ‖j v‖ ≤ C * ‖T v‖)
    (z : ℂ) (hz : z ∉ Complex.ofReal '' Ici C⁻¹) :
    ∃ R : H →L[ℂ] V, (∀ y, T (R y) - z • j (R y) = y) ∧
      ∀ v, R (T v - z • j v) = v := by
  by_contra h
  exact hz (domainSpectrum_lower T j hc hp hC he h)

end ANNS.BanachPencil
