module

public import ANNS.ChapterIII.ExponentialColumn

/-! # ANNS III.2.17. Appendix p.899. The frames e and exp(z)e and the coefficient −dz. -/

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

theorem unchanged (U : Opens (H n)) : Substitution id U U :=
  ⟨fun _ _ ↦ analyticAt_id,fun _ h ↦ h⟩

theorem pull_id (v : Local U) : (unchanged U).pullForm v = v :=
  evaluate_ext fun x hx ↦ by rw [(unchanged _).pullForm_apply _ hx,hol_id,back_one]; rfl

namespace Exponential

def matrix (a : ℂ) : Entries plane 1 1 := fun _ _ ↦ chi a

theorem matrix_hol (a : ℂ) : HolomorphicEntries (matrix a) :=
  fun _ _ x _ ↦ analytic a x

def change (a : ℂ) := act (unchanged plane) (matrix a)

theorem change_apply (a : ℂ) (v : Column plane 1) (i : Fin 1) :
    change a v i = times (chi a) (v 0) := by
  rw [change,act_apply,Finset.univ_unique,Finset.sum_singleton,pull_id]; rfl

theorem inverse (a : ℂ) (v : Column plane 1) : change (-a) (change a v) = v := by
  funext i
  rw [Subsingleton.elim i (0 : Fin 1),change_apply,change_apply]
  apply evaluate_ext
  intro x _
  rw [eval_times,eval_times,smul_smul,chi_val,chi_val,← Complex.exp_add,
    neg_mul,neg_add_cancel,Complex.exp_zero,one_smul]

theorem change_value (a b : ℂ) : change a (value b) = value (a+b) := by
  funext i
  rw [change_apply,value,times_pure,chi_mul]; rfl

theorem change_form (a b : ℂ) : change a (form b) = form (a+b) := by
  funext i
  rw [change_apply,form,times_pure,chi_mul]; rfl

theorem mini_exercise_2_17_ii :
    change (-1) (value 0) = value (-1) ∧
    exterior plane 1 (value 0) = 0 ∧
    change 1 (exterior plane 1 (value (-1))) = -form 0 ∧
    change 1 (exterior plane 1 (value (-1))) ≠ exterior plane 1 (value 0) ∧
    component plane 1 .anti (value (-1)) = 0 := by
  have h : (-1 : ℂ) • form 0 = - form 0 := neg_one_smul ℂ (form 0)
  simp only [change_value,add_zero,d_value,zero_smul,map_smul,change_form,add_neg_cancel,h,
    dbar_value]
  have nz {T : Type} [AddCommGroup T] (v : T) (hv : v ≠ 0) : -v ≠ 0 := neg_ne_zero.mpr hv
  exact ⟨trivial,trivial,trivial,nz (form 0) dz_ne,trivial⟩

theorem not_natural : ¬ ∀ g : Entries plane 1 1, HolomorphicEntries g →
    (∀ v, exterior plane 1 (act (unchanged plane) g v) =
      act (unchanged plane) g (exterior plane 1 v)) := by
  intro h
  apply mini_exercise_2_17_ii.2.2.2.1
  have he := h _ (matrix_hol 1) (value (-1))
  change exterior plane 1 (change 1 (value (-1))) = _ at he
  rw [change_value,add_neg_cancel] at he
  exact he.symm

end Exponential

end ANNS.ChapterIII.Bidegree.WithFrame
