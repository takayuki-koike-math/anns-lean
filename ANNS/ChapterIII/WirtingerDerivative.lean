module

public import ANNS.ChapterIII.QuadraticOrder
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # ANNS III.1.9–16. The complex-linear and conjugate-linear parts of the real derivative -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Wirtinger

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {f g : E → ℂ} {x : E}

def D (f : E → ℂ) (x v : E) : ℂ :=
  (fderiv ℝ f x v - I * fderiv ℝ f x (I • v)) / 2

def Db (f : E → ℂ) (x v : E) : ℂ :=
  (fderiv ℝ f x v + I * fderiv ℝ f x (I • v)) / 2

theorem D_add (f : E → ℂ) (x u v : E) : D f x (u+v) = D f x u + D f x v := by
  simp only [D,smul_add,map_add]
  ring

theorem D_I (f : E → ℂ) (x u : E) : D f x (I • u) = I * D f x u := by
  simp only [D,smul_smul,I_mul_I,neg_one_smul,map_neg]
  apply Complex.ext <;> simp <;> ring

theorem D_real (f : E → ℂ) (x u : E) (r : ℝ) : D f x (r • u) = (r:ℂ) * D f x u := by
  simp only [D,smul_comm I r,map_smul,real_smul]
  ring

theorem D_smul (f : E → ℂ) (x u : E) (c : ℂ) : D f x (c • u) = c * D f x u := by
  conv_lhs => rw [← re_add_im c,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul,
    D_add,D_real,D_real,D_I]
  rw [← mul_assoc,← add_mul,re_add_im]

theorem real_deriv (f : E → ℂ) (x u : E) : fderiv ℝ f x u = D f x u + Db f x u := by
  unfold D Db
  ring

theorem Db_conj (hf : DifferentiableAt ℝ f x) (v : E) :
    Db (fun y ↦ conj (f y)) x v = conj (D f x v) := by
  have hh : fderiv ℝ (fun y ↦ conj (f y)) x =
    Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  simp [Db,D,hh,map_ofNat]

theorem D_conj (hf : DifferentiableAt ℝ f x) (v : E) :
    D (fun y ↦ conj (f y)) x v = conj (Db f x v) := by
  have hh : fderiv ℝ (fun y ↦ conj (f y)) x =
    Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  simp [Db,D,hh,map_ofNat,sub_eq_add_neg]

theorem D_holomorphic (hf : DifferentiableAt ℂ f x) (v : E) :
    D f x v = fderiv ℂ f x v := by
  rw [D,(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars',map_smul,smul_eq_mul,
    ← mul_assoc,I_mul_I,neg_one_mul]
  ring

theorem Db_holomorphic (hf : DifferentiableAt ℂ f x) (v : E) : Db f x v = 0 := by
  rw [Db,(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars',map_smul,smul_eq_mul,
    ← mul_assoc,I_mul_I,neg_one_mul,add_neg_cancel,zero_div]

theorem D_chain {g : E → F} {f : F → ℂ} (hf : DifferentiableAt ℝ f (g x))
    (hg : DifferentiableAt ℂ g x) (v : E) :
    D (f ∘ g) x v = D f (g x) (fderiv ℂ g x v) := by
  simp only [D,(hf.hasFDerivAt.comp x (hg.hasFDerivAt.restrictScalars ℝ)).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',map_smul]

end ANNS.ChapterIII.Wirtinger
