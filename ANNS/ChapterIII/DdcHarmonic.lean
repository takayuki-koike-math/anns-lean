module

public import ANNS.ChapterIII.EvaluateDdc

/-! # ANNS III.1.11. Vanishing of the two-form for C², complex-valued coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Levi

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {f g : H n → ℂ} {x : H n}

open Cartesian Bidegree

theorem ddc_vanish (hf : ContDiffAt ℝ 2 f x) :
    (∀ u v, ddc f x u v = 0) ↔ hessian f x = 0 := by
  constructor
  · intro he
    have h (u v) : levi f x u v = levi f x v u := by
      have hh := ddc_two hf u v
      rw [he,mul_zero,eq_comm,mul_eq_zero,or_iff_right I_ne_zero,sub_eq_zero] at hh
      exact hh
    ext i j
    have hh := h (I • e i) (e j)
    rw [levi_left,levi_right hf,conj_I,h (e j) (e i),neg_mul] at hh
    have h₁ : I * levi f x (e i) (e j) = 0 := by
      linear_combination hh / 2
    exact (mul_eq_zero.mp h₁).resolve_left I_ne_zero
  · intro he u v
    have h₁ := ddc_two hf u v
    rw [levi_matrix hf,levi_matrix hf,he,h_matrix,h_matrix,zero_mulVec,zero_mulVec,
      dotProduct_zero,dotProduct_zero,sub_zero,mul_zero] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero two_ne_zero
      (ofReal_ne_zero.mpr Real.pi_ne_zero))

theorem ddc_harmonic (hf : ContDiffAt ℝ 2 f x) (h : ∀ u v, ddc f x u v = 0) :
    annsLaplacian f x = 0 := harmonic_of_zero hf ((ddc_vanish hf).mp h)

end ANNS.ChapterIII.Levi
