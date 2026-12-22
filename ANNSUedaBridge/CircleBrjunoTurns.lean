module

public import ANNSUedaBridge.CircleBrjunoLift
public import ANNSUedaBridge.WeldingCircleConclusion

/-! # ANNS III.3.11. Descent through the complex exponential in turns. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}
variable {K : ℕ → ℂ → ℂ}

def turn (z : ℂ) := wv 1 z

theorem turn_hol (z : ℂ) : AnalyticAt ℂ turn z := wv_hol 1 z
theorem turn_formula (z : ℂ) : turn z = Complex.exp ((2*Real.pi*I)*z) := by
  unfold turn wv freq
  push_cast
  congr 1
  ring
theorem circle (x : ℝ) : turn x = (Circle.exp (2*Real.pi*x) : ℂ) := by
  rw [turn_formula,Circle.coe_exp]
  push_cast
  congr 1
  ring
theorem turn_deriv (z : ℂ) : deriv turn z ≠ 0 := by
  let c := (2*Real.pi*I:ℂ)
  have p : c ≠ 0 := by unfold c; exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  rw [show turn = fun z => Complex.exp (c*z) from funext turn_formula,
    ((hasDerivAt_id' z).const_mul c).cexp.deriv,mul_one]
  exact mul_ne_zero (Complex.exp_ne_zero _) p

theorem turn_equal (e : turn z = turn w) : ∃ n : ℤ, z = w+n := by
  rw [turn_formula,turn_formula,Complex.exp_eq_exp_iff_exists_int] at e
  obtain ⟨n,h⟩ := e
  refine ⟨n,mul_left_cancel₀ (show (2*Real.pi*I:ℂ) ≠ 0 from
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero) ?_⟩
  rw [h];ring

theorem turn_int (w : ℂ) (n : ℤ) : turn (w+n) = turn w := by
  have h : Periodic turn 1 := wv_period 1
  simpa using h.int_mul n w

theorem Chart.add_int (c : Chart H r A B) (z : ℂ) (n : ℤ) : H (z+n) = H z+n := by
  have h : Periodic (fun z => H z-z) 1 := fun z => by simp [c.periodic]
  have e := h.int_mul n z
  rw [mul_one] at e
  exact sub_eq_iff_eq_add.mp e |>.trans (by abel)

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
