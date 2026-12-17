module

public import ANNS.ChapterIII.LineIndependence
public import ANNS.ChapterI.LineExponential

/-! # ANNS III.2.22. The sign and factor of a logarithmic transition in the convention of II.3.86 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

abbrev period := ANNS.LineClass.period

theorem period_ne : period ≠ 0 := ANNS.LineClass.period_ne

theorem dc_period : dcScale * period = (1 / 2 : ℂ) := by
  have h := period_ne
  rw [dcScale,show 4 * (Real.pi : ℂ) * I = 2 * period by rw [period,ANNS.LineClass.period]; ring]
  field_simp

theorem period_norm (z : ℂ) :
    (Real.log (‖exp (period * z)‖ ^ 2) : ℂ) = period * (z - conj z) := by
  rw [Complex.norm_exp,Real.log_pow,Real.log_exp,period,ANNS.LineClass.period]
  apply Complex.ext
  · simp [Complex.mul_re,Complex.mul_im]
    ring
  · simp [Complex.mul_re,Complex.mul_im]

def realPart (f : Scalar U) : Scalar U := (1/2 : ℂ) • (f + barScalar U f)

theorem realPart_value (f : Scalar U) (x : H n) :
    (realPart f).val x = ((f.val x).re : ℂ) := by
  change (1/2 : ℂ) * (f.val x + conj (f.val x)) = _
  rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem realPart_scalar (f : Scalar U) :
    scalar U (realPart f) =
      (1/2 : ℂ) • (scalar U f + cbar U (scalar U f)) := by
  rw [realPart,map_smul,map_add,cbar_scalar]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
