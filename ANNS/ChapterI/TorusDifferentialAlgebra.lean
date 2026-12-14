module

public import ANNS.ChapterI.TorusSmoothDerivatives
public import ANNS.ChapterI.SmoothSchwarz

/-! # Differential algebra of actual smooth periodic functions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff ComplexConjugate

namespace ANNS.TorusSmooth
open TorusL2

@[simp] theorem cover_add {n : ℕ} (f g : space n) : cover (f+g)=cover f+cover g := rfl
@[simp] theorem cover_sub {n : ℕ} (f g : space n) : cover (f-g)=cover f-cover g := rfl
@[simp] theorem cover_neg {n : ℕ} (f : space n) : cover (-f)= -cover f := rfl
@[simp] theorem cover_smul {n : ℕ} (c : ℂ) (f : space n) : cover (c • f)=c • cover f := rfl

theorem derivative_add {n : ℕ} (v : Fin n → ℝ) (f g : space n) :
    derivative v (f+g)=derivative v f+derivative v g := by
  apply cover_injective n
  ext x
  simp only [cover_add,cover_derivative,Pi.add_apply]
  rw [fderiv_add ((cover_smooth f).differentiable (by simp)).differentiableAt
    ((cover_smooth g).differentiable (by simp)).differentiableAt]
  rfl

theorem derivative_smul {n : ℕ} (v : Fin n → ℝ) (c : ℂ) (f : space n) :
    derivative v (c • f)=c • derivative v f := by
  apply cover_injective n
  ext x
  simp only [cover_smul,cover_derivative,Pi.smul_apply]
  rw [fderiv_const_smul ((cover_smooth f).differentiable (by simp)).differentiableAt]
  rfl

def derivativeLM {n : ℕ} (v : Fin n → ℝ) : space n →ₗ[ℂ] space n where
  toFun := derivative v
  map_add' := derivative_add v
  map_smul' := derivative_smul v

theorem derivative_comm {n : ℕ} (v w : Fin n → ℝ) (f : space n) :
    derivative v (derivative w f)=derivative w (derivative v f) := by
  apply cover_injective n
  ext x
  simp only [cover_derivative]
  exact SmoothPartials.word_swap isOpen_univ (cover_smooth f).contDiffOn v w [] (mem_univ x)

def multiply {n : ℕ} (f g : space n) : space n :=
  ⟨f.val*g.val,(cover_smooth f).mul (cover_smooth g)⟩

@[simp] theorem multiply_apply {n : ℕ} (f g : space n) (x : Torus n) :
    (multiply f g).val x=f.val x*g.val x := rfl

@[simp] theorem cover_multiply {n : ℕ} (f g : space n) : cover (multiply f g)=cover f*cover g := rfl

theorem derivative_multiply {n : ℕ} (v : Fin n → ℝ) (f g : space n) :
    derivative v (multiply f g)=multiply (derivative v f) g+multiply f (derivative v g) := by
  apply cover_injective n
  ext x
  simp only [cover_derivative,cover_add,cover_multiply,Pi.add_apply,Pi.mul_apply]
  rw [fderiv_mul ((cover_smooth f).differentiable (by simp)).differentiableAt
    ((cover_smooth g).differentiable (by simp)).differentiableAt]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

def conjugate {n : ℕ} (f : space n) : space n :=
  ⟨⟨fun x ↦ conj (f.val x),Complex.continuous_conj.comp f.val.continuous⟩,
    Complex.conjCLE.contDiff.comp (cover_smooth f)⟩

@[simp] theorem conjugate_apply {n : ℕ} (f : space n) (x : Torus n) :
    (conjugate f).val x=conj (f.val x) := rfl

@[simp] theorem cover_conjugate {n : ℕ} (f : space n) :
    cover (conjugate f)=fun x ↦ conj (cover f x) := rfl

theorem derivative_conjugate {n : ℕ} (v : Fin n → ℝ) (f : space n) :
    derivative v (conjugate f)=conjugate (derivative v f) := by
  apply cover_injective n
  ext x
  simp only [cover_derivative,cover_conjugate]
  have he := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
    (((cover_smooth f).differentiable (by simp)).differentiableAt.hasFDerivAt)
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℂ ↦ L v) he.fderiv

end ANNS.TorusSmooth
