module

public import ANNS.ChapterIII.StrictRealTuple

/-! # ANNS III.2.85. The matrix identity on a real tube, with the factor 1/4 and both real directions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Chain

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

open Strict ANNS

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F : H n → E} {χ : E → ℝ}

open ANNS.ChapterIII.Gradient.Complexification

variable {G : H n → R m} {q : R m → ℝ} {p : R m} {D₀ : Set (R m)}

def reVec (m : ℕ) : H m →L[ℝ] R m :=
  ContinuousLinearMap.pi fun i ↦ Complex.reCLM.comp (ContinuousLinearMap.proj i)

theorem re_apply (x : H m) (i : Fin m) : reVec m x i = (x i).re := rfl

theorem re_section (p : R m) : reVec m (includeReal m p) = p := rfl

theorem re_imag (p : R m) : reVec m (Complex.I • includeReal m p) = 0 := by
  ext i
  simp [re_apply,includeReal_apply]

theorem re_basis (j : Fin m) : reVec m (e j) = basis j := by
  ext i
  by_cases h : i = j <;> simp [re_apply,e,basis,h]

theorem re_basis_imag (j : Fin m) : reVec m (Complex.I • e j) = 0 := by
  ext i
  by_cases h : i = j <;> simp [re_apply,e,h]

theorem re_ne {v : H m} (hv : v ≠ 0) : reVec m v ≠ 0 ∨ reVec m (Complex.I • v) ≠ 0 := by
  by_contra! h
  apply hv
  funext i
  apply Complex.ext
  · exact congrFun h.1 i
  · simpa [re_apply] using congrFun h.2 i

variable {z : H m}

theorem re_second (hq : ContDiffAt ℝ 2 q (reVec m z)) (v w : H m) :
    sndD (q ∘ reVec m) z v w = sndD q (reVec m z) (reVec m v) (reVec m w) := by
  rw [sndD_comp hq (reVec m).contDiff.contDiffAt,sndD_linear,map_zero,zero_add,
    (reVec m).fderiv]

theorem tube_hessian (hq : ContDiffAt ℝ 2 q (reVec m z)) :
    matrix (q ∘ reVec m) z = (1/4:ℝ) • realMatrix q (reVec m z) := by
  ext i j : 1
  rw [matrix_entry,mixed (hq.comp z (reVec m).contDiff.contDiffAt)]
  simp only [re_second hq,re_basis,re_basis_imag,Matrix.smul_apply,real_entry,four,Complex.real_smul]
  simp [sndD]
  ring

theorem tube_quad (hq : ContDiffAt ℝ 2 q (reVec m z)) (v : H m) :
    quad (q ∘ reVec m) z v =
      (Convexity.hessian q (reVec m z) (reVec m v) (reVec m v) +
        Convexity.hessian q (reVec m z) (reVec m (Complex.I • v)) (reVec m (Complex.I • v)))/4 := by
  rw [quad_real,re_second hq,re_second hq]
  rfl

end ANNS.ChapterIII.Plurisubharmonic.Chain
