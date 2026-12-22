module

public import ANNS.ChapterIII.UedaCorrectedForm
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # ANNS V.4.6. The two first derivatives in the Levi form of the squared modulus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} {s χ : E → ℝ} {t ε : ℝ}

def co (f : E → ℂ) (x : E) : ℂ := conj (f x)
def modulus (f : E → ℂ) (x : E) : ℝ := ‖f x‖ ^ 2
def phase (z : ℂ) : ℂ := conj z / z

theorem phase_unit {z : ℂ} (h : z ≠ 0) : ‖phase z‖ = 1 := by
  rw [phase,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr h)]

theorem smooth_co {k : WithTop ℕ∞} (h : ContDiffAt ℝ k f x) : ContDiffAt ℝ k (co f) x :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x h

theorem smooth_modulus {k : WithTop ℕ∞} (h : ContDiffAt ℝ k f x) :
    ContDiffAt ℝ k (modulus f) x :=
  (contDiff_norm_sq ℝ).contDiffAt.comp x h

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem rc_modulus (f : E → ℂ) : rc (modulus f) = fun y => f y * co f y := by
  funext y
  rw [rc,modulus,co,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem d_modulus (h : DifferentiableAt ℝ f x) (u : E) :
    D (rc (modulus f)) x u = D f x u * conj (f x) + f x * D (co f) x u := by
  rw [rc_modulus,D_mul h (show DifferentiableAt ℝ (co f) x from smooth_conj h)]
  rfl

theorem db_self (h : DifferentiableAt ℝ f x) (u : E) :
    Db f x u = conj (D (co f) x u) := by
  unfold co
  rw [D_conj h,starRingEnd_self_apply]

theorem db_modulus (h : DifferentiableAt ℝ f x) (u : E) :
    Db (rc (modulus f)) x u = conj (D (co f) x u) * conj (f x) + f x * conj (D f x u) := by
  rw [rc_modulus,db_mul h (show DifferentiableAt ℝ (co f) x from smooth_conj h),db_self h]
  unfold co
  rw [Db_conj h]

theorem relative_modulus (h : DifferentiableAt ℝ f x) (hne : f x ≠ 0) (u : E) :
    relativeD (modulus f) x u = D f x u * (f x)⁻¹ + D (co f) x u * conj ((f x)⁻¹) := by
  have hc : conj (f x) ≠ 0 := by simpa using hne
  rw [relativeD,d_modulus h,rc_modulus,map_inv₀]
  change _ / (f x * conj (f x)) = _
  field_simp

theorem levi_modulus (h : ContDiffAt ℝ 2 f x) (u v : E) :
    levi (rc (modulus f)) x u v =
      levi f x u v * conj (f x) + f x * conj (levi f x v u) +
      (D f x u * conj (D f x v) + D (co f) x u * conj (D (co f) x v)) := by
  rw [rc_modulus,levi_mul h (smooth_co h),db_self (dx h)]
  unfold co
  rw [Db_conj (dx h),levi_conj h]
  ring

end ANNS.ChapterIII.UedaLevi
