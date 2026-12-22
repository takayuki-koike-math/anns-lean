module

public import ANNSUedaBridge.HermanTaylorUniform

/-! # ANNS III.3.11. Rescaled quadratic jet with cubic remainder. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r d K C : ℝ}
/-- The normalized one-step map along the reference orbit. -/
def localStep (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (x s : ℝ) (w : ℂ) :=
  perSlope V F x (s*w) / (s:ℂ)

def quadraticJet (V : CircleDeg1Liftˣ) (x s : ℝ) :=
  s * nonlinearity (V:CircleDeg1Lift) x / 2

theorem TaylorControl.jet_le (a : TaylorControl V F r K) (x : ℝ) (o : 0 < s) :
    ‖(quadraticJet V x s:ℂ)‖ ≤ K*s := by
  rw [norm_real,Real.norm_eq_abs,quadraticJet,abs_div,abs_mul,abs_of_pos o,
    abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have l := a.pos
  nlinarith [mul_le_mul_of_nonneg_left (a.second x) o.le]

theorem localStep_error_eq (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (x : ℝ)
    (o : 0 < s) (w : ℂ) :
    (s:ℂ)*(localStep V F x s w - w - quadraticJet V x s*w^2) =
      perSlope V F x (s*w) - taylorPart V x (s*w) := by
  rw [localStep,mul_sub,mul_sub,mul_div_cancel₀ _ (ofReal_ne_zero.mpr o.ne'),
    quadraticJet,taylorPart]
  push_cast
  ring

theorem TaylorControl.local_error (a : TaylorControl V F r K) (x : ℝ) (o : 0 < s)
    (h : s * ‖w‖ < r) :
    ‖localStep V F x s w - w - quadraticJet V x s*w^2‖ ≤ K*s^2*‖w‖^3 := by
  have t : ‖(s:ℂ)*w‖ = s*‖w‖ := by rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos o]
  have p := a.error x (s*w) (t.trans_lt h)
  rw [← localStep_error_eq V F x o,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos o,t] at p
  exact le_of_mul_le_mul_left (p.trans_eq (by ring)) o
end Herman
end
end ANNS.ChapterIII.Dynamics
