module

public import ANNS.ChapterIII.DcBracket
public import ANNS.ChapterIII.QuadraticModel

/-! # ANNS III.1.16(iii). The Levi pairing recovered from d dᶜ -/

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

open Jet Cartesian

theorem form_parts (hr : ContDiffAt ℝ 2 ρ x) (u v : H n) :
    (form ρ x u v).re = Real.pi * ddc ρ x u (I • v) ∧
    (form ρ x u v).im = -Real.pi * ddc ρ x u v := by
  have h₁ := ddc_eval hr u v
  have h₂ := ddc_eval hr u (I • v)
  unfold sndD at h₁ h₂
  have h := hr.isSymmSndFDerivAt (by simp)
  rw [h v (I • u)] at h₁
  rw [smul_smul,I_mul_I,neg_one_smul,map_neg,h (I • v) (I • u)] at h₂
  rw [form,levi_formula (smooth_lift hr),second_real hr,second_real hr,second_real hr,second_real hr]
  simp [sndD,div_eq_mul_inv]
  constructor <;> linarith

theorem form_pair (hr : ContDiffAt ℝ 2 ρ x) (u v : H n) :
    form ρ x u v = (Real.pi:ℂ) * (ddc ρ x u (I • v) - I * ddc ρ x u v) := by
  obtain ⟨h₁,h₂⟩ := form_parts hr u v
  apply Complex.ext <;> simp [h₁,h₂]

theorem w_components (u : H n) : dz (realIn u - I • J n (realIn u)) = (2:ℂ) • u := by
  rw [← lift10_eq]
  ext i
  apply Complex.ext <;> simp [dz,lift10] <;> ring

theorem mini_exercise_1_16_iii (hr : ContDiffAt ℝ 2 ρ x) (u : H n) :
    let w := realIn u - I • J n (realIn u)
    form ρ x (dz w) (dz w) = (↑(4 * Real.pi * ddc ρ x u (I • u)) : ℂ) := by
  dsimp only
  rw [w_components,form,levi_left,levi_right (smooth_lift hr),map_ofNat,
    ← form,form_real_diag hr,ddc_diag hr]
  push_cast
  ring

theorem flat_iff_ddc (hr : ContDiffAt ℝ 2 ρ x) :
    FlatAt ρ x ↔ ∀ u ∈ tangent ρ x, ∀ v ∈ tangent ρ x, ddc ρ x u v = 0 := by
  constructor
  · intro h u hu v hv
    have e := (form_parts hr u v).2
    rw [h u hu v hv,zero_im,eq_comm,mul_eq_zero,or_iff_right (neg_ne_zero.mpr Real.pi_ne_zero)] at e
    exact e
  · intro h u hu v hv
    rw [form_pair hr,h u hu v hv,h u hu _ ((tangent ρ x).smul_mem I hv)]
    simp

end ANNS.ChapterIII.Hypersurface
