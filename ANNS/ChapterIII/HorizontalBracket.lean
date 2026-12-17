module

public import ANNS.ChapterIII.LeviDdc
public import ANNS.ChapterIII.TangentDerivative

/-! # ANNS III.1.16(iv). The horizontal bracket and independence of local extensions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {n : ℕ} {ρ σ a : H n → ℝ} {M : Set (H n)} {x : H n}

open Cartesian VectorField

variable {U V U' V' : H n → H n}

def Horizontal (M : Set (H n)) (ρ : H n → ℝ) (x : H n) (U : H n → H n) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ M → U y ∈ tangent ρ y

theorem horizontal_zero (hr : Defines M 2 ρ x) (hU : Horizontal M ρ x U) :
    ∀ᶠ y in 𝓝 x, y ∈ M → fderiv ℝ ρ y (U y) = 0 ∧ fderiv ℝ ρ y (I • U y) = 0 := by
  filter_upwards [hU,hr.regularity] with y hu hy
  exact fun h ↦ (formula_102 ((show ContDiffAt ℝ 2 ρ y from hy).differentiableAt
    (by norm_num)) _).mp (hu h)

theorem bracket_congr (hr : Defines M 2 ρ x) (hU : Horizontal M ρ x U)
    (hV : Horizontal M ρ x V) (dU : DifferentiableAt ℝ U x) (dV : DifferentiableAt ℝ V x)
    (dU' : DifferentiableAt ℝ U' x) (dV' : DifferentiableAt ℝ V' x)
    (h₁ : ∀ᶠ y in 𝓝 x, y ∈ M → U y = U' y) (h₂ : ∀ᶠ y in 𝓝 x, y ∈ M → V y = V' y) :
    lieBracket ℝ U V x = lieBracket ℝ U' V' x := by
  have e₁ := tangent_deriv_eq hr dV dV' h₂ ((horizontal_zero hr hU).self_of_nhds hr.mem).1
  have e₂ := tangent_deriv_eq hr dU dU' h₁ ((horizontal_zero hr hV).self_of_nhds hr.mem).1
  rw [lieBracket,lieBracket,e₁,e₂,h₁.self_of_nhds hr.mem,h₂.self_of_nhds hr.mem]

theorem horizontal_bracket (hr : Defines M 2 ρ x) (hU : Horizontal M ρ x U)
    (hV : Horizontal M ρ x V) (dU : DifferentiableAt ℝ U x) (dV : DifferentiableAt ℝ V x) :
    4 * Real.pi * ddc ρ x (U x) (V x) = fderiv ℝ ρ x (I • lieBracket ℝ U V x) ∧
    fderiv ℝ ρ x (lieBracket ℝ U V x) = 0 := by
  have hρ : ContDiffAt ℝ 2 ρ x := Filter.Eventually.self_of_nhds hr.regularity
  have hd := (hρ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have zU := horizontal_zero hr hU
  have zV := horizontal_zero hr hV
  have u := (zU.self_of_nhds hr.mem).1
  have v := (zV.self_of_nhds hr.mem).1
  rw [mini_exercise_1_16_ii hρ dU dV,bracket_function hρ dU dV,
    tangent_deriv_zero hr (diff_rotated hρ dV) (zV.mono fun _ h hy ↦ (h hy).2) u,
    tangent_deriv_zero hr (diff_rotated hρ dU) (zU.mono fun _ h hy ↦ (h hy).2) v,
    tangent_deriv_zero hr (hd.clm_apply dV) (zV.mono fun _ h hy ↦ (h hy).1) u,
    tangent_deriv_zero hr (hd.clm_apply dU) (zU.mono fun _ h hy ↦ (h hy).1) v]
  simp

theorem bracket_horizontal_iff (hr : Defines M 2 ρ x) (hU : Horizontal M ρ x U)
    (hV : Horizontal M ρ x V) (dU : DifferentiableAt ℝ U x) (dV : DifferentiableAt ℝ V x) :
    lieBracket ℝ U V x ∈ tangent ρ x ↔ ddc ρ x (U x) (V x) = 0 := by
  obtain ⟨he,ht⟩ := horizontal_bracket hr hU hV dU dV
  have hρ : ContDiffAt ℝ 2 ρ x := Filter.Eventually.self_of_nhds hr.regularity
  rw [formula_102 (hρ.differentiableAt (by norm_num)),← he,ht,and_iff_right rfl,
    mul_eq_zero,or_iff_right (mul_ne_zero (by norm_num) Real.pi_ne_zero)]

end ANNS.ChapterIII.Hypersurface
