module

public import ANNS.ChapterIII.HermitianMetric

/-! # ANNS III.1.3–4. Fundamental form and underlying real metric -/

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

/-- Formula (95) evaluated in the complexified tangent frame. -/
def omega (A : Mat n) (u v : TC n) : ℂ :=
  I * (dz u ⬝ᵥ A *ᵥ dzBar v - dz v ⬝ᵥ A *ᵥ dzBar u)

theorem formula_95 (A : Mat n) (u v : TC n) :
    omega A u v = I * ∑ j, ∑ k, A j k *
      (dz u j * dzBar v k - dz v j * dzBar u k) := by
  unfold omega
  congr 1
  simp only [mulVec,dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

theorem omega_frame (A : Mat n) (u v : H n) :
    omega A (partialZ u) (partialZ v) = 0 ∧
    omega A (partialBar u) (partialBar v) = 0 ∧
    omega A (partialZ u) (partialBar v) = I * (u ⬝ᵥ A *ᵥ v) := by
  simp [omega]

theorem bar_partialZ (v : H n) : bar (partialZ v) = partialBar (star v) := by
  ext i <;> simp [bar,partialZ,partialBar,lift10,lift01,map_ofNat]

theorem h_omega (A : Mat n) (u v : H n) :
    h A u v = -I * omega A (partialZ u) (bar (partialZ v)) := by
  rw [bar_partialZ,(omega_frame _ _ _).2.2,← mul_assoc,neg_mul,I_mul_I,neg_neg,
    one_mul,h_matrix]

/-- Orthogonal sum of h and the conjugate form on the two eigenspaces. -/
def hC (A : Mat n) (u v : TC n) : ℂ :=
  h A (dz u) (dz v) + conj (h A (star (dzBar u)) (star (dzBar v)))

def g (A : Mat n) (u v : H n) : ℝ := (hC A (realIn u) (realIn v)).re

theorem hC_real (A : Mat n) (u v : H n) :
    hC A (realIn u) (realIn v) = (2:ℂ) * (h A u v).re := by
  simp only [hC,dz_realIn,dzBar_realIn]
  change h A u v + conj (h A (star (star u)) (star (star v))) = _
  rw [star_star,star_star]
  apply Complex.ext <;> simp
  ring

theorem g_eq (A : Mat n) (u v : H n) : g A u v = 2 * (h A u v).re := by
  simp [g,hC_real]

theorem g_symm (hA : A.IsHermitian) (u v : H n) : g A v u = g A u v := by
  rw [g_eq,g_eq,h_symm hA u v,conj_re]

theorem g_pos (hA : A.PosDef) (u : H n) (hu : u ≠ 0) : 0 < g A u u := by
  rw [g_eq]
  exact mul_pos (by norm_num) (Complex.pos_iff.mp (h_positive hA u hu)).1

theorem omega_real (hA : A.IsHermitian) (u v : H n) :
    omega A (realIn u) (realIn v) = ((-2 * (h A u v).im : ℝ) : ℂ) := by
  simp only [omega,dz_realIn,dzBar_realIn]
  change I * (u ⬝ᵥ A *ᵥ star v - v ⬝ᵥ A *ᵥ star u) = _
  rw [← h_matrix,← h_matrix,h_symm hA u v]
  apply Complex.ext <;> simp
  ring

theorem g_J (hA : A.IsHermitian) (u v : H n) :
    (g A u v : ℂ) = omega A (realIn u) (J n (realIn v)) := by
  rw [J_realIn,omega_real hA,g_eq,h_right]
  simp

theorem mini_exercise_1_4 (hA : A.IsHermitian) (j k : Fin n) :
    g A (e j) (e k) = 2 * (A j k).re ∧
    g A (e j) (I • e k) = 2 * (A j k).im ∧
    g A (I • e j) (I • e k) = 2 * (A j k).re ∧
    ∀ u v, (g A u v : ℂ) = omega A (realIn u) (J n (realIn v)) := by
  refine ⟨?_,?_,?_,g_J hA⟩ <;> simp [g_eq,h_left,h_right,h_e]

end ANNS.ChapterIII.OneOne
