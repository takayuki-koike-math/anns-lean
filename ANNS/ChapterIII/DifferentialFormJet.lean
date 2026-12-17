module

public import ANNS.ChapterIII.OneOneExterior

/-! # ANNS III.1.9. The exterior derivative and the cyclic first derivative -/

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

def cyclic (a : H n → Mat n) (x u v w : H n) : ℂ :=
  (jet a x u v w - jet a x v u w) + (jet a x v w u - jet a x w v u) +
    (jet a x w u v - jet a x u w v)

theorem form_direction (ha : Smooth a x) (hr : RealNear a x)
    (u : H n) (v : Fin 2 → H n) :
    fderiv ℝ (fun y ↦ form a y v) x u =
      I * ((jet a x u (v 0) (v 1) + conj (jet a x u (v 1) (v 0))) -
        (jet a x u (v 1) (v 0) + conj (jet a x u (v 0) (v 1)))) := by
  have hd (j k : Fin 2) := (ha.h (v j) (v k)).differentiableAt (by simp)
  simp only [form_value]
  rw [fderiv_const_mul ((hd 0 1).fun_sub (hd 1 0)),
    fderiv_fun_sub (hd 0 1) (hd 1 0)]
  simp only [smul_apply,smul_eq_mul,sub_apply,real_h ha hr]

theorem dform_value (ha : Smooth a x) (hr : RealNear a x) (v : Fin 3 → H n) :
    extDeriv (form a) x v =
      I * (cyclic a x (v 0) (v 1) (v 2) - conj (cyclic a x (v 0) (v 1) (v 2))) := by
  rw [extDeriv_apply (form_deriv ha),Fin.sum_univ_three]
  simp only [form_direction ha hr]
  have h0 : (0 : Fin 3).removeNth v = ![v 1,v 2] := by
    funext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth v = ![v 0,v 2] := by
    funext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth v = ![v 0,v 1] := by
    funext i; fin_cases i <;> rfl
  simp [h0,h1,h2,cyclic]
  ring

end ANNS.ChapterIII.NormalCoordinates
