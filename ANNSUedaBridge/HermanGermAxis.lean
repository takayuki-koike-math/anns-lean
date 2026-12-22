module

public import ANNSUedaBridge.HermanGermJet

/-! # ANNS III.3.11. Return to the unit interval after welding a rescaled germ. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
variable {T W : CircleDeg1Liftˣ} {b₁ b₂ : ℝ → ℝ} {δ : ℝ}
def germAxis (δ : ℝ) (J : ℂ → ℂ) (x : ℝ) := δ * (J ((x/δ:ℝ):ℂ)).re

theorem Welded.germ_near (h : Welded δ⁻¹ 5 F J) (p : 0 < δ) (x : ℝ) :
    |germAxis δ J x - x| ≤ δ/100000 := by
  have e := (abs_re_le_norm _).trans (h.near (↑(x/δ:ℝ)))
  rw [sub_re,ofReal_re] at e
  rw [germAxis,show δ * (J ((x/δ:ℝ):ℂ)).re - x = δ*((J ((x/δ:ℝ):ℂ)).re - x/δ) by
    rw [mul_sub,mul_div_cancel₀ _ p.ne'],abs_mul,abs_of_pos p]
  exact (mul_le_mul_of_nonneg_left e p.le).trans_eq (by ring)

theorem Welded.germ_reg (h : Welded δ⁻¹ 5 F J) (p : 0 < δ) (i : x ∈ Icc (0:ℝ) 1) :
    AnalyticAt ℝ (germAxis δ J) x ∧ 0 < deriv (germAxis δ J) x := by
  have a : -1/25 ≤ x/δ := le_trans (by norm_num) (div_nonneg i.1 p.le)
  have b : x/δ - δ⁻¹ ≤ 1/25 := by
    linarith [div_le_div_of_nonneg_right i.2 p.le,one_div δ]
  have e := h.axis_hol a b
  have v : HasDerivAt (fun t : ℝ => t/δ) (1/δ) x := (hasDerivAt_id' x).div_const _
  refine ⟨analyticAt_const.mul (e.comp (f:=fun t => t/δ) analyticAt_id.div_const),?_⟩
  unfold germAxis
  apply lt_of_lt_of_eq _ ((e.differentiableAt.hasDerivAt.comp x v).const_mul δ).deriv.symm
  exact mul_pos p (mul_pos (h.axis_pos a b) (by positivity))
end Herman
end
end ANNS.ChapterIII.Dynamics
