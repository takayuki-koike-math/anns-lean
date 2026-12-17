module

public import ANNS.ChapterIII.MovingFrame
public import ANNS.ChapterIII.ConjugateWedge
public import ANNS.ChapterI.ExteriorProductOne
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! # ANNS III.1.3, III.1.9. Realization of (95) using the exterior product of I.8 -/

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

open FormConjugation ScalarExteriorProduct

def coord (i : Fin n) : FormC (H n) 1 :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := H n) (F := ℂ) (0 : Fin 1)
    ((ContinuousLinearMap.proj i : H n →L[ℂ] ℂ).restrictScalars ℝ)

theorem coord_apply (i : Fin n) (v : Fin 1 → H n) : coord i v = v 0 i := rfl

def basic (i j : Fin n) : FormC (H n) 2 :=
  ScalarExteriorProduct.wedge (coord i) (FormConjugation.bar (coord j))

theorem basic_apply (i j : Fin n) (v : Fin 2 → H n) :
    basic i j v = v 0 i * conj (v 1 j) - v 1 i * conj (v 0 j) := by
  rw [basic,wedge_one_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,
    neg_smul,oneToLinear_apply,bar_apply,coord_apply]
  change -(conj (v 0 j) * v 1 i + -(conj (v 1 j) * v 0 i)) = _
  ring

def form (a : H n → Mat n) (x : H n) : FormC (H n) 2 :=
  ∑ i, ∑ j, (I * a x i j) • basic i j

theorem form_eval (a : H n → Mat n) (x : H n) (v : Fin 2 → H n) :
    form a x v = omega (a x) (realIn (v 0)) (realIn (v 1)) := by
  rw [formula_95]
  simp only [form,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    basic_apply,dz_realIn,dzBar_realIn,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rfl

theorem form_value (a : H n → Mat n) (x : H n) (v : Fin 2 → H n) :
    form a x v = I * (h (a x) (v 0) (v 1) - h (a x) (v 1) (v 0)) := by
  rw [form_eval,omega,dz_realIn,dz_realIn,dzBar_realIn,dzBar_realIn,h_matrix,h_matrix]
  rfl

theorem form_deriv (ha : Smooth a x) : DifferentiableAt ℝ (form a) x := by
  unfold form
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  exact fun j _ ↦ ((differentiableAt_const I).mul (ha.diff i j)).smul (differentiableAt_const _)

end ANNS.ChapterIII.NormalCoordinates
