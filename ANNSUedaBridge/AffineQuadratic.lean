module

public import ANNSUedaBridge.AffineObstruction
public import ANNS.ChapterIII.UedaSquaredModulus

/-! # ANNS V.4.10. First and mixed derivatives of ε + Ψ². -/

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


def sq (ε : ℝ) (q : E → ℂ) (z : E) : ℝ := ε + modulus q z
def energy (q : E → ℂ) (z v : E) := ‖D q z v‖^2 + ‖D (co q) z v‖^2
def value (t : E → ℝ) (z v : E) := (levi (rc t) z v v).re
def formD (t : E → ℝ) (z v : E) := D (rc t) z v

theorem sq_smooth {k : WithTop ℕ∞} (h : ContDiffAt ℝ k q z) (ε : ℝ) :
    ContDiffAt ℝ k (sq ε q) z := contDiffAt_const.add (smooth_modulus h)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem rc_sq (ε : ℝ) (q : E → ℂ) :
    rc (sq ε q) = fun z => (ε : ℂ) + rc (modulus q) z :=
  funext fun _ => Complex.ofReal_add _ _

theorem d_sq (h : DifferentiableAt ℝ q z) (ε : ℝ) (v : E) :
    formD (sq ε q) z v = D q z v * conj (q z) + q z * D (co q) z v := by
  have hm : DifferentiableAt ℝ (rc (modulus q)) z := by
    rw [rc_modulus]
    exact h.mul (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z h)
  rw [formD,rc_sq,d_add (differentiableAt_const _) hm,d_const,zero_add,d_modulus h]

theorem l_sq (h : Pluriharmonic.At q z) (ε : ℝ) (v : E) :
    levi (rc (sq ε q)) z v v = (energy q z v : ℂ) := by
  rw [rc_sq,levi_add contDiffAt_const (rc_smooth (smooth_modulus h.1)),
    levi_const,zero_add,levi_modulus h.1,h.2,map_zero,zero_mul,mul_zero,zero_add,zero_add]
  simp only [energy,Complex.ofReal_add,Complex.ofReal_pow,mul_comm _ (conj _),Complex.conj_mul']

theorem sq_value (h : Pluriharmonic.At q z) (ε : ℝ) (v : E) :
    value (sq ε q) z v = energy q z v := by rw [value,l_sq h,Complex.ofReal_re]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem sq_pos (q : E → ℂ) (z : E) : 1 ≤ sq 1 q z := le_add_of_nonneg_right (sq_nonneg _)

theorem energy_pos (q : E → ℂ) (z v : E) : 0 ≤ energy q z v := add_nonneg
  (sq_nonneg _) (sq_nonneg _)

end Calculus

end
end ANNS.ChapterV.Affine
