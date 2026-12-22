module

public import ANNS.ChapterIII.AxisLaplacian

/-! # ANNS III.2.101. The one-variable distributional formula (58) fixes the intersection mass -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace Axes

open PotentialCurrent Poles Hypersurface
open scoped Laplacian
variable {i j : Fin 2}

open OneOne Plurisubharmonic.Representation

open Jet Levi InnerProductSpace OneVariable.Radial

theorem pull_potential (j : Fin 2) :
    Potential line (logCoord j ∘ embed j) := by rw [log_self]; exact potential _

theorem ray_zero (j : Fin 2) : ray j 0 = 0 := (embed j).map_zero

def scale : ℂ := (2 * (Real.pi : ℂ))⁻¹

theorem evaluation (j : Fin 2) (φ : Test plane) :
    scale * (Complex.I * (param j).value (realValue (logCoord j))
      (onTests plane .hol (onTests plane .anti (φ ⊗ₜ[ℂ] 1)))) = φ 0 := by
  have h := fundamental_solution (φ.contDiff.comp (ray_smooth j)) (ray_compact j φ) 0
  rw [Function.comp_apply,ray_zero,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat] at h
  have hn : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  apply mul_left_cancel₀ (show (4:ℂ) * (Real.pi : ℂ) ≠ 0 from by positivity)
  rw [← h,← mul_assoc,scale,show 4 * (Real.pi : ℂ) * (2 * (Real.pi : ℂ))⁻¹ = 2 by
      field_simp; ring,ProperParam.value,show (Axes.line : Set (H 1)) = univ from rfl,
      setIntegral_univ,coord_integral,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall ?_)
  intro t
  rw [lap_axis,Complex.real_smul,(embed j).fderiv,log_real,coord_embed]
  change 2 * (Complex.I * ((Real.log (‖t‖ ^ 2) : ℂ) * sample (embed j)
    (Frame.ev (ray j t) _))) = _
  rw [mul_left_comm Complex.I,sample_second _ _ (by trivial)]
  simp [logDist,sqr,tangent]
  ring

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
