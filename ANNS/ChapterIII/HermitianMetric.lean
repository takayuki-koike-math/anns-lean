module

public import ANNS.ChapterIII.ComplexFrame
public import ANNS.ChapterI.HermitianSignature

/-! # ANNS III.1.3–4. The Hermitian matrix in the coordinate conventions of (95) -/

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

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- ANNS writes components in rows on the left and takes h linear in the first argument. -/
def h (A : Mat n) (u v : H n) : ℂ := HermitianSignature.matrixForm Aᵀ u v

theorem h_matrix (A : Mat n) (u v : H n) : h A u v = u ⬝ᵥ A *ᵥ star v := by
  rw [h,HermitianSignature.matrixForm,mulVec_transpose,dotProduct_comm,dotProduct_mulVec]

theorem h_symm (hA : A.IsHermitian) (u v : H n) : h A v u = conj (h A u v) := by
  change star u ⬝ᵥ Aᵀ *ᵥ v = star (star v ⬝ᵥ Aᵀ *ᵥ u)
  rw [Matrix.star_dotProduct,star_mulVec,hA.transpose.eq,dotProduct_mulVec]

theorem h_positive (hA : A.PosDef) (u : H n) (hu : u ≠ 0) : 0 < h A u u :=
  hA.transpose.dotProduct_mulVec_pos hu

theorem h_semidef (hA : A.PosSemidef) (u : H n) : 0 ≤ h A u u :=
  hA.transpose.dotProduct_mulVec_nonneg u

theorem h_add_left (A : Mat n) (u v w : H n) :
    h A (u+v) w = h A u w + h A v w := by
  simp only [h_matrix,add_dotProduct]

theorem h_add_right (A : Mat n) (u v w : H n) :
    h A w (u+v) = h A w u + h A w v := by
  simp only [h_matrix,star_add,mulVec_add,dotProduct_add]

theorem h_left (A : Mat n) (c : ℂ) (u v : H n) :
    h A (c • u) v = c * h A u v := by
  simp only [h_matrix,smul_dotProduct,smul_eq_mul]

theorem h_right (A : Mat n) (c : ℂ) (u v : H n) :
    h A u (c • v) = conj c * h A u v := by
  simp only [h_matrix,star_smul,mulVec_smul,dotProduct_smul,smul_eq_mul,star_def]

def e (j : Fin n) : H n := Pi.single j 1

theorem star_e (j : Fin n) : star (e j) = e j := by
  ext k
  by_cases h : k = j <;> simp [h,e]

theorem h_e (A : Mat n) (j k : Fin n) : h A (e j) (e k) = A j k := by
  rw [h_matrix,star_e,e,e,single_dotProduct,one_mul,mulVec,dotProduct_single,mul_one]

end ANNS.ChapterIII.OneOne
