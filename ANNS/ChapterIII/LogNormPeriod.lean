module

public import ANNS.ChapterIII.LogNormBranch
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # ANNS III.2.78. The period πi of ∂ log |z| and obstruction to a global real part on the punctured plane. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic.Punctured

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

variable {x y z c : ℂ} {f g h : ℂ → ℂ}

open MeasureTheory

theorem logNorm_D (hz : z ∈ domain) : D logNorm z 1 = (2:ℂ)⁻¹ * z⁻¹ := by
  obtain ⟨W,hw,ho,ha,he⟩ := branch_near hz
  have hp : Primitive W logNorm ((2:ℂ)⁻¹ • branch z) := half_primitive ho ha he
  exact (hp.complex hw).hasDerivAt.unique ((branch_deriv hz).const_mul (2:ℂ)⁻¹)

theorem double_logNorm_D (hz : z ∈ domain) : 2 * D logNorm z 1 = z⁻¹ := by
  rw [logNorm_D hz,← mul_assoc,mul_inv_cancel₀ two_ne_zero,one_mul]

def period (f : ℂ → ℂ) : ℂ := ∮ z in C(0,1), D f z 1

theorem circle_subset : sphere (0:ℂ) 1 ⊆ domain := by
  intro z hz
  change z ≠ 0
  intro h
  simp [h] at hz

theorem period_zero (hp : ∃ g, Primitive domain f g) : period f = 0 := by
  obtain ⟨g,hg⟩ := hp
  exact circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := g) (f' := fun z ↦ D f z 1)
    zero_le_one (fun _ hz ↦ (hg.complex (circle_subset hz)).hasDerivAt.hasDerivWithinAt)

theorem logNorm_period : period logNorm = Real.pi * I := by
  unfold period
  rw [circleIntegral.integral_congr zero_le_one
    (g := fun z ↦ (2:ℂ)⁻¹ * z⁻¹) (fun _ hz ↦ logNorm_D (circle_subset hz)),
    circleIntegral.integral_const_mul]
  have h := circleIntegral.integral_sub_center_inv (0:ℂ) (R := 1) one_ne_zero
  simp only [sub_zero] at h
  rw [h]
  ring

theorem no_primitive : ¬ ∃ g, Primitive domain logNorm g := by
  intro h
  have e := period_zero h
  rw [logNorm_period] at e
  exact mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero e

theorem exercise_2_78_ii :
    On domain logNorm ∧ ¬ RealPart domain (fun z ↦ Real.log ‖z‖) :=
  ⟨logNorm_pluri,fun h ↦ no_primitive (h.splits.primitive open_domain)⟩

end ANNS.ChapterIII.Pluriharmonic.Punctured
