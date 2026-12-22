module

public import ANNSUedaBridge.AffineWeight

/-! # ANNS V.4.10. Real-valued Levi calculus and the exact cost of a product. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open Wirtinger Levi UedaLevi
namespace Calculus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z v : E} {q : E → ℂ} {s t : E → ℝ} {a ε : ℝ}


theorem plus (h : ContDiffAt ℝ 2 s z) (k : ContDiffAt ℝ 2 t z) (v : E) :
    value (s+t) z v = value s z v + value t z v := by
  have e : rc (s+t) = fun y => rc s y + rc t y := funext fun _ => Complex.ofReal_add _ _
  rw [value,e,levi_add (rc_smooth h) (rc_smooth k),Complex.add_re]
  rfl

theorem scaled (h : ContDiffAt ℝ 2 s z) (a : ℝ) (v : E) :
    value (a • s) z v = a * value s z v := by
  have e : rc (a • s) = fun y => (a : ℂ) * rc s y := funext fun _ => Complex.ofReal_mul _ _
  rw [value,e,levi_scale _ (rc_smooth h),Complex.re_ofReal_mul]
  rfl

theorem formD_plus (h : DifferentiableAt ℝ s z) (k : DifferentiableAt ℝ t z) (v : E) :
    formD (s+t) z v = formD s z v + formD t z v := by
  have e : rc (s+t) = fun y => rc s y + rc t y := funext fun _ => Complex.ofReal_add _ _
  rw [formD,e,d_add (rc_diff h) (rc_diff k)]
  rfl

theorem formD_scaled (h : DifferentiableAt ℝ s z) (a : ℝ) (v : E) :
    formD (a • s) z v = (a : ℂ) * formD s z v := by
  have e : rc (a • s) = fun y => (a : ℂ) * rc s y := funext fun _ => Complex.ofReal_mul _ _
  rw [formD,e,d_scale _ (rc_diff h)]
  rfl

theorem product_value (h : ContDiffAt ℝ 2 s z) (k : ContDiffAt ℝ 2 t z) (v : E) :
    s z * value t z v + t z * value s z v -
      2 * ‖formD s z v‖ * ‖formD t z v‖ ≤ value (s*t) z v := by
  have e : rc (s*t) = fun y => rc s y * rc t y := funext fun _ => Complex.ofReal_mul _ _
  have r (a b : ℂ) : -(‖a‖ * ‖b‖) ≤ (a*b).re :=
    by rw [← norm_mul];exact (abs_le.mp (Complex.abs_re_le_norm _)).1
  have ha := r (conj (formD s z v)) (formD t z v)
  have hb := r (formD s z v) (conj (formD t z v))
  rw [Complex.norm_conj] at ha hb
  unfold value
  rw [e,levi_mul (rc_smooth h) (rc_smooth k),db_rc (h.differentiableAt (by norm_num)),
    db_rc (k.differentiableAt (by norm_num)),Complex.add_re,Complex.add_re,Complex.add_re,
    show rc s z = (s z : ℂ) from rfl,show rc t z = (t z : ℂ) from rfl,
    Complex.re_ofReal_mul,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]
  unfold formD at *
  linarith

end Calculus

end
end ANNS.ChapterV.Affine
