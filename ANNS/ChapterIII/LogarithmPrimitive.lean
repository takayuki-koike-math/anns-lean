module

public import ANNS.ChapterIII.ExponentialLogNorm

/-! # ANNS III.2.22. dᶜ of the logarithmic modulus is d of the real part -/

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

theorem hol_bar {f : Scalar U} (hf : AnalyticOnNhd ℂ f.val U) :
    onForms U .hol (cbar U (scalar U f)) = 0 := by
  have he := cbar_partial .anti (scalar U f)
  rw [anti_scalar hf,map_zero] at he
  exact he.symm

theorem dc_period_sub_conj {f : Scalar U} (hf : AnalyticOnNhd ℂ f.val U) :
    dc (direction U) (period • (scalar U f - cbar U (scalar U f))) =
      d (direction U) (scalar U (realPart f)) := by
  rw [realPart_scalar]
  change dcScale • (onForms U .hol _ - onForms U .anti _) =
    onForms U .hol _ + onForms U .anti _
  simp only [map_smul,map_add,map_sub,hol_bar hf,anti_scalar hf,sub_zero,zero_sub,add_zero,
    zero_add,smul_neg,sub_neg_eq_add,← smul_add,smul_smul,dc_period]

theorem dc_logarithm {f p q : Scalar U} (hf : AnalyticOnNhd ℂ f.val U)
    (he : ∀ z ∈ U, p.val z - q.val z = (Real.log (‖exp (period * f.val z)‖ ^ 2) : ℂ)) :
    dc (direction U) (scalar U p) - dc (direction U) (scalar U q) =
      d (direction U) (scalar U (realPart f)) := by
  have e : p - q = period • (f - barScalar U f) := by
    apply scalar_ext
    intro z hz
    exact (he z hz).trans (period_norm _)
  rw [← map_sub,← map_sub,e,map_smul,map_sub,← cbar_scalar,dc_period_sub_conj hf]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
