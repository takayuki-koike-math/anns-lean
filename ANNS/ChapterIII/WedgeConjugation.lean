module

public import ANNS.ChapterIII.BundleConnections
public import ANNS.ChapterIII.TotalForms

/-! # ANNS III.2.20. Conjugation on local forms, including the real exterior derivative. -/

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

/-- Conjugation preserves the order of the wedge factors. -/
def cbar (U : Opens (H n)) : Local U →+* Local U where
  toFun := barField (barScalar U)
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := evaluate_ext fun x hx ↦ by
    rw [evaluate_bar,show evaluate U x 1 = 1 from map_one (ev ⟨x,hx⟩),map_one]
  map_mul' v w := evaluate_ext fun x _ ↦ by
    rw [evaluate_bar,wedge_eval,wedge_eval,evaluate_bar,evaluate_bar,map_mul]

theorem cbar_smul (a : ℂ) (v : Local U) : cbar U (a • v) = conj a • cbar U v :=
  map_smulₛₗ (barField (barScalar U)) a v

theorem cbar_twice (v : Local U) : cbar U (cbar U v) = v := by
  apply evaluate_ext
  intro z _
  change evaluate U z (barField _ (barField _ _)) = _
  rw [evaluate_bar,evaluate_bar,barAlg_twice]

theorem cbar_scalar (f : Scalar U) : cbar U (scalar U f) = scalar U (barScalar U f) := by
  change barField _ (f ⊗ₜ[ℂ] (1 : Alg n)) = _
  rw [barField_basic,map_one]
  rfl

theorem cbar_partial (t : Side) (v : Local U) :
    cbar U (onForms U t v) = onForms U (swapSide t) (cbar U v) :=
  barField_derivative (barScalar_direction U) t v

theorem cbar_d (v : Local U) : cbar U (d (direction U) v) = d (direction U) (cbar U v) := by
  change cbar _ (onForms U .hol v + onForms U .anti v) =
    onForms U .hol _ + onForms U .anti _
  rw [map_add,cbar_partial,cbar_partial,add_comm]; rfl

theorem pull_bar (h : Substitution F U V) (v : Local V) :
    pull h (cbar V v) = cbar U (pull h v) :=
  h.pullForm_bar v

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
