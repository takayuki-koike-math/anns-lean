module

public import ANNS.ChapterIII.NormalMetric

/-! # ANNS III.1.3, 8, 9. Pullbacks and the inverse of (95) in real tangent vectors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {a : H n → Mat n} {x : H n}

open FormConjugation

theorem form_pull (a : H n → Mat n) {F : H n → H n} {z : H n}
    (hf : DifferentiableAt ℂ F z) :
    form (pullMetric a F) z = (form a (F z)).compContinuousLinearMap (fderiv ℝ F z) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change _ = form a (F z) (fderiv ℝ F z ∘ v)
  simp only [form_value,h_pullMetric,(hf.hasFDerivAt.restrictScalars ℝ).fderiv,
    ContinuousLinearMap.coe_restrictScalars',Function.comp_apply]

theorem recover (a : H n → Mat n) (x u v : H n) :
    h (a x) u v = (form a x ![u,I • v] - I * form a x ![u,v]) / 2 := by
  simp [form_value,h_left,h_right]
  apply Complex.ext <;> simp
  ring

theorem formula_95_injective {b : H n → Mat n} (he : form a x = form b x) :
    a x = b x := by
  ext i j
  rw [← h_e (a x) i j,← h_e (b x) i j,recover a,recover b,he]

theorem real_iff_hermitian (a : H n → Mat n) (x : H n) :
    FormConjugation.bar (form a x) = form a x ↔ (a x).IsHermitian := by
  constructor
  · intro hr
    have hc (u v : H n) : conj (form a x ![u,v]) = form a x ![u,v] :=
      DFunLike.congr_fun hr _
    apply Matrix.ext
    intro i j
    rw [conjTranspose_apply,star_def,← h_e (a x) j i,← h_e (a x) i j,recover a,
      map_div₀,map_sub,map_mul,conj_I,hc,hc,map_ofNat]
    simp [form_value,h_left,h_right]
    apply Complex.ext <;> simp
    ring
  · intro hh
    apply ContinuousAlternatingMap.ext
    intro v
    rw [bar_apply,form_eval,omega_real hh]
    simp [map_ofNat]

end ANNS.ChapterIII.NormalCoordinates
