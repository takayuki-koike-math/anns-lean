module

public import ANNS.ChapterIII.FlatExterior
public import ANNS.ChapterIII.EvaluateDc

/-! # ANNS III.2.17. Exponential coefficients on the complex line in the Appendix. -/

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

namespace Exponential

abbrev plane : Opens (H 1) := ⊤

def coord : H 1 →L[ℂ] ℂ := ContinuousLinearMap.proj (0 : Fin 1)

theorem analytic (a : ℂ) (x : H 1) :
    AnalyticAt ℂ (fun z : H 1 ↦ Complex.exp (a * z 0)) x :=
  ((analyticAt_const (v := a)).mul (coord.analyticAt x)).cexp'

def chi (a : ℂ) : Scalar plane :=
  ⟨fun z ↦ Complex.exp (a * z 0),
    fun x _ ↦ ((analytic a x).contDiffAt.restrict_scalars ℝ).contDiffWithinAt,
    fun _ h ↦ (h trivial).elim⟩

theorem chi_val (a : ℂ) (x : H 1) : (chi a).val x = Complex.exp (a * x 0) := rfl

theorem chi_mul (a b : ℂ) : byScalar (chi a) (chi b) = chi (a+b) := by
  apply scalar_ext
  intro x _
  rw [byScalar_apply,chi_val,chi_val,chi_val,add_mul,Complex.exp_add]

theorem chi_anti (a : ℂ) (i : Fin 1) : partialOp (direction plane) .anti i (chi a) = 0 :=
  (annihilates_iff _).mpr (fun x _ ↦ analytic a x) i

theorem chi_hol (a : ℂ) :
    partialOp (direction plane) .hol 0 (chi a) = a • chi a := by
  apply scalar_ext
  intro x hx
  have he : HasFDerivAt (chi a).val ((chi a).val x • (a • coord)) x :=
    (coord.hasFDerivAt.const_mul a).cexp
  rw [partial_hol _ _ hx,D_holomorphic he.differentiableAt,he.fderiv]
  simp [coord,OneOne.e,mul_comm]

def value (a : ℂ) : Column plane 1 := fun _ ↦ chi a ⊗ₜ[ℂ] (1 : Alg 1)

def form (a : ℂ) : Column plane 1 := fun _ ↦ chi a ⊗ₜ[ℂ] basisGen .hol 0

theorem dbar_value (a : ℂ) : component plane 1 .anti (value a) = 0 := by
  funext i
  simp only [component_apply,value,onForms,derivative,derive_simple,chi_anti,
    zero_tmul,Finset.sum_const_zero,Pi.zero_apply]

theorem d_value (a : ℂ) : exterior plane 1 (value a) = a • form a := by
  rw [exterior,LinearMap.add_apply,dbar_value,add_zero]
  funext i
  simp only [component_apply,value,onForms,derivative,derive_simple,Finset.univ_unique,
    Finset.sum_singleton,show (default : Fin 1) = 0 from rfl,mul_one,chi_hol,
    Pi.smul_apply,form,smul_tmul']

theorem dz_ne : form 0 ≠ 0 := by
  intro h
  have k := congrArg (fun v : Column plane 1 ↦
    realizeOne (1 : H 1) (evaluate plane 0 (v 0))) h
  simp [form,evaluate_basic,chi_val,realizeOne_hol] at k

end Exponential

end ANNS.ChapterIII.Bidegree.WithFrame
