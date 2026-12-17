module

public import ANNS.ChapterIII.LocalCurrentScalar
public import ANNS.ChapterIII.LocalSmoothScalar

/-! # ANNS III.1.10 and (99). Smooth forms, test forms and currents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

variable {Ω : Opens (H n)}

abbrev TestOp (Ω : Opens (H n)) (v : H n) : Module.End ℂ (Test Ω) :=
  (testDirection Ω v).toLinearMap

/-- Transposition applies the same Wirtinger combination to the test function. -/
theorem transposed (s : Side) (i : Fin n) (T : Current Ω) (φ : Test Ω) :
    partialOp (currentDirection Ω) s i T φ = - T (partialOp (TestOp Ω) s i φ) := by
  rw [partialOp_apply,partialOp_apply]
  change (1/2:ℂ) * (currentDirection Ω (OneOne.e i) T φ +
    phaseD s * currentDirection Ω (I • OneOne.e i) T φ) = _
  rw [currentDirection_apply,currentDirection_apply,map_smul,map_add,map_smul]
  simp only [smul_eq_mul,TestOp,ContinuousLinearMap.coe_coe]
  ring

theorem partial_hol (i : Fin n) (f : Scalar Ω) {x : H n} (hx : x ∈ Ω) :
    (partialOp (direction Ω) .hol i f).val x = Wirtinger.D f.val x (OneOne.e i) := by
  change (1/2:ℂ) * ((direction Ω (OneOne.e i) f).val x +
    -I * (direction Ω (I • OneOne.e i) f).val x) = _
  rw [(direction_eq _ _ hx).self_of_nhds,(direction_eq _ _ hx).self_of_nhds,Wirtinger.D]
  ring

theorem partial_anti (i : Fin n) (f : Scalar Ω) {x : H n} (hx : x ∈ Ω) :
    (partialOp (direction Ω) .anti i f).val x = Wirtinger.Db f.val x (OneOne.e i) := by
  change (1/2:ℂ) * ((direction Ω (OneOne.e i) f).val x +
    I * (direction Ω (I • OneOne.e i) f).val x) = _
  rw [(direction_eq _ _ hx).self_of_nhds,(direction_eq _ _ hx).self_of_nhds,Wirtinger.Db]
  ring

abbrev onForms (Ω : Opens (H n)) := derivative (direction Ω)
abbrev onTests (Ω : Opens (H n)) := derivative (TestOp Ω)
abbrev onCurrents (Ω : Opens (H n)) := derivative (currentDirection Ω)

/-- The two squares vanish on every exterior degree, including all bidegree subspaces. -/
theorem mini_exercise_1_10 (Ω : Opens (H n)) (s : Side) :
    (∀ α, onForms Ω s (onForms Ω s α) = 0) ∧
    (∀ φ, onTests Ω s (onTests Ω s φ) = 0) ∧
    (∀ T, onCurrents Ω s (onCurrents Ω s T) = 0) :=
  ⟨square _ _ (partial_comm (direction_comm Ω) s s),
    square _ _ (partial_comm (R := TestOp Ω) (test_comm Ω) s s),
    square _ _ (partial_comm (current_comm Ω) s s)⟩

theorem mixed_forms (Ω : Opens (H n)) (α : Field (Scalar Ω) n) :
    onForms Ω .hol (onForms Ω .anti α) + onForms Ω .anti (onForms Ω .hol α) = 0 :=
  (double_complex (direction_comm Ω) α).2.2

theorem mixed_currents (Ω : Opens (H n)) (T : Field (Current Ω) n) :
    onCurrents Ω .hol (onCurrents Ω .anti T) + onCurrents Ω .anti (onCurrents Ω .hol T) = 0 :=
  (double_complex (current_comm Ω) T).2.2

end ANNS.ChapterIII.Bidegree
