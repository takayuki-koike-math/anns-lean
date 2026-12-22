module

public import ANNSUedaBridge.AffineQuadratic

/-! # ANNS V.4.10. Sharp normal derivative and Levi formulas for real powers. -/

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


def power (s : E → ℝ) (a : ℝ) (z : E) := s z ^ a

theorem power_smooth {k : WithTop ℕ∞} (hs : ContDiffAt ℝ k s z)
    (hz : 0 < s z) (a : ℝ) : ContDiffAt ℝ k (power s a) z :=
  hs.rpow contDiffAt_const hz.ne'

theorem power_derivative (hs : DifferentiableAt ℝ s z)
    (hz : 0 < s z) (a : ℝ) (v : E) :
    ‖formD (power s a) z v‖ = |a| * (power s a z / s z) * ‖formD s z v‖ := by
  change ‖D (pw s a) z v‖ = _
  rw [d_power hs hz.ne',pw_sub _ _ _ hz.ne',norm_mul,norm_mul,norm_div,
    pw,rc,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hz.le _),Real.norm_of_nonneg hz.le,Real.norm_eq_abs]
  rfl

theorem power_value (hs : ContDiffAt ℝ 2 s z)
    (hz : 0 < s z) (a : ℝ) (v : E) :
    value (power s a) z v =
      a * (power s a z / s z) * (value s z v + (a-1) * (‖formD s z v‖^2 / s z)) := by
  change (levi (pw s a) z v v).re = _
  rw [levi_pw hs hz.ne',pw_sub _ _ _ hz.ne',primary,db_rc (hs.differentiableAt (by norm_num)),
    mul_comm _ (conj _),Complex.conj_mul']
  have e : (a:ℂ) * (pw s a z / rc s z) = ↑(a * (power s a z / s z)) := by
    simp [pw,rc,power]
  have h : ((a:ℂ) - 1) * ((‖D (rc s) z v‖ : ℂ)^2 / rc s z) =
      Complex.ofReal ((a-1) * (‖formD s z v‖^2 / s z)) := by simp [rc,formD]
  rw [e,h,Complex.re_ofReal_mul,Complex.add_re,Complex.ofReal_re]
  rfl

def cross (q : E → ℂ) (z v : E) : ℂ :=
  D q z v * conj (q z) - q z * D (co q) z v

theorem parallelogram (hq : Pluriharmonic.At q z) (ε : ℝ) (v : E) :
    ‖formD (sq ε q) z v‖^2 + ‖cross q z v‖^2 =
      2 * ‖q z‖^2 * energy q z v := by
  rw [d_sq (hq.1.differentiableAt (by norm_num)),cross,
    parallelogram_law_with_norm ℝ,norm_mul,norm_mul,Complex.norm_conj,energy]
  ring

end Calculus

end
end ANNS.ChapterV.Affine
