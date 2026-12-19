module

public import ANNS.ChapterIII.WeightedCauchyIntegral

/-! # ANNS III.2.108. Sharp Cauchy inequality for a semidefinite Hermitian endomorphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace ANNS.ChapterIII.L2Existence


open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ[ℂ] E}

theorem map_nonneg (h : ∀ x, 0 ≤ ⟪x,T x⟫_ℂ) : T.IsPositive := by
  refine (LinearMap.isPositive_iff_complex T).mpr ?_
  intro x
  have h' : 0 ≤ ⟪T x,x⟫_ℂ := by
    rw [← inner_conj_symm]
    obtain ⟨ha,hb⟩ := Complex.nonneg_iff.mp (h x)
    exact Complex.nonneg_iff.mpr ⟨ha,by rw [Complex.conj_im,← hb,neg_zero]⟩
  obtain ⟨he,hm⟩ := Complex.nonneg_iff.mp h'
  exact ⟨Complex.ext rfl hm,he⟩

@[instance_reducible] def preForm (h : T.IsPositive) : PreInnerProductSpace.Core ℂ E where
  inner x y := ⟪T x,y⟫_ℂ
  conj_inner_symm x y := (inner_conj_symm _ _).trans (h.isSymmetric _ _).symm
  re_inner_nonneg x := h.re_inner_nonneg_left x
  add_left x y z := by rw [map_add,inner_add_left]
  smul_left x y c := by rw [map_smul,inner_smul_left]

theorem map_cauchy (h : T.IsPositive) (x y : E) :
    ‖⟪T x,y⟫_ℂ‖ ^ 2 ≤ (⟪x,T x⟫_ℂ).re * (⟪y,T y⟫_ℂ).re := by
  let _ := preForm h
  have H := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) x y
  change ‖⟪T x,y⟫_ℂ‖ * ‖⟪T y,x⟫_ℂ‖ ≤ (⟪T x,x⟫_ℂ).re * (⟪T y,y⟫_ℂ).re at H
  rw [h.isSymmetric y x,norm_inner_symm y (T x),h.isSymmetric x x,h.isSymmetric y y] at H
  exact (sq _).trans_le H

end ANNS.ChapterIII.L2Existence
