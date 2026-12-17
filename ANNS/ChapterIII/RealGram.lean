module

public import ANNS.ChapterIII.FundamentalForm

/-! # ANNS III.1.25. The real Gram matrix in the coordinate frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.OneOne

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

/-- First the real axes, then the imaginary ones. The ordering here is used
only for the Gram determinant, so it contributes no orientation sign. -/
def axes (n : ℕ) : Fin n ⊕ Fin n → H n := Sum.elim e fun i ↦ I • e i

def block (A : Mat n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks (A.map re) (A.map im) (-(A.map im)) (A.map re)

def gram (A : Mat n) := Matrix.of fun i j ↦ g A (axes n i) (axes n j)

theorem gram_block (A : Mat n) : gram A = (2:ℝ) • block A := by
  ext i j
  cases i <;> cases j <;>
    simp [gram,block,axes,g_eq,h_left,h_right,h_e]

def conversion (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks 1 (I • 1) 1 ((-I) • 1)

theorem conversion_nonzero (n : ℕ) : (conversion n).det ≠ 0 := by
  let _ : Invertible (1 : Mat n) := invertibleOne
  unfold conversion
  rw [det_fromBlocks₁₁, invOf_one, Matrix.one_mul, Matrix.one_mul, ← sub_smul,
    det_smul, det_one]
  exact mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _
    (by intro hz; have := congrArg Complex.im hz; simp at this; linarith))
    one_ne_zero)

theorem convert_block (A : Mat n) :
    conversion n * ofRealHom.mapMatrix (block A) =
      fromBlocks ((starRingEnd ℂ).mapMatrix A) 0 0 A * conversion n := by
  have h : ofRealHom.mapMatrix (block A) =
      fromBlocks (A.map (fun z ↦ (z.re:ℂ))) (A.map (fun z ↦ (z.im:ℂ)))
      (-(A.map (fun z ↦ (z.im:ℂ)))) (A.map (fun z ↦ (z.re:ℂ))) := by
    ext i j
    cases i <;> cases j <;> simp [block]
  rw [h,conversion, fromBlocks_multiply,fromBlocks_multiply]
  simp only [Matrix.one_mul,Matrix.mul_one,smul_mul_assoc, mul_smul_comm,
    smul_zero,add_zero,zero_add]
  congr 1 <;> ext i j <;> apply Complex.ext <;> simp

theorem block_det (A : Mat n) : ((block A).det : ℂ) = conj A.det * A.det := by
  have h := congrArg Matrix.det (convert_block A)
  rw [det_mul,det_mul,det_fromBlocks_zero₂₁,← RingHom.map_det,← RingHom.map_det,
    mul_comm (conversion n).det] at h
  exact mul_right_cancel₀ (conversion_nonzero n) h

theorem gram_det (hA : A.PosDef) : (gram A).det = (2^n * A.det.re)^2 := by
  have hb : (block A).det = A.det.re^2 := by
    have h := congrArg Complex.re (block_det A)
    have hi : A.det.im = 0 := (Complex.pos_iff.mp hA.det_pos).2.symm
    simpa [mul_re, hi, sq] using h
  rw [gram_block, det_smul, Fintype.card_sum, Fintype.card_fin,hb,pow_add,mul_pow, ← sq]

theorem volume_density (hA : A.PosDef) : Real.sqrt (gram A).det = 2^n * A.det.re := by
  rw [gram_det hA, Real.sqrt_sq (mul_pos (pow_pos (by norm_num) _)
    (Complex.pos_iff.mp hA.det_pos).1).le]

end ANNS.ChapterIII.OneOne
