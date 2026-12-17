module

public import ANNS.ChapterIII.LeviChange

/-! # ANNS III.1.12(iv). Multiplicities under a real rescaling -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {n : ℕ} {ρ σ a : H n → ℝ} {M : Set (H n)} {x : H n}

/-- Real parts of all roots, counted with multiplicity. For Hermitian matrices
every root is real, see `values_hermitian`. -/
def values (A : Mat n) : Multiset ℝ := A.charpoly.roots.map Complex.re

theorem values_hermitian {A : Mat n} (hA : A.IsHermitian) :
    values A = Multiset.map hA.eigenvalues Finset.univ.val := by
  rw [values,hA.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  rfl

open Unitary Polynomial in
theorem values_scale {A : Mat n} (hA : A.IsHermitian) (c : ℝ) :
    values ((c:ℂ) • A) = (values A).map (c * ·) := by
  let d := (c:ℂ) • (RCLike.ofReal ∘ hA.eigenvalues : Fin n → ℂ)
  have e : ((c:ℂ) • A).charpoly = ∏ i, (X - C (d i)) := by
    conv_lhs =>
      rw [hA.spectral_theorem, ← map_smul, ← diagonal_smul, conjStarAlgAut_apply,
        charpoly_mul_comm, ← mul_assoc]
    simp only [coe_star_mul_self, one_mul, charpoly_diagonal]
    rfl
  rw [values_hermitian hA,values,e,Polynomial.roots_prod]
  · simp only [roots_X_sub_C,Multiset.bind_singleton,Multiset.map_map]
    congr 1
    ext i
    simp [d,Function.comp_def]
  · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

/-- Positive, negative and null indices, in this order. -/
def inertia (A : Mat n) : ℕ × ℕ × ℕ :=
  ((values A).countP (0 < ·), (values A).countP (· < 0), (values A).countP (· = 0))

theorem inertia_pos {A : Mat n} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) :
    inertia ((c:ℂ) • A) = inertia A := by
  unfold inertia
  rw [values_scale hA]
  simp only [Multiset.countP_map]
  simp [Multiset.countP_eq_card_filter,mul_neg_iff,hc,hc.ne',not_lt.mpr hc.le]

theorem inertia_neg {A : Mat n} (hA : A.IsHermitian) {c : ℝ} (hc : c < 0) :
    inertia ((c:ℂ) • A) = ((inertia A).2.1,(inertia A).1,(inertia A).2.2) := by
  unfold inertia
  rw [values_scale hA]
  simp only [Multiset.countP_map]
  simp [Multiset.countP_eq_card_filter,mul_pos_iff,mul_neg_iff,hc,hc.ne,not_lt.mpr hc.le]

theorem rank_scale (A : Mat n) {c : ℝ} (hc : c ≠ 0) :
    ((c:ℂ) • A).rank = A.rank :=
  Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_iff_ne_zero.mpr
    (by exact_mod_cast hc))

end ANNS.ChapterIII.Hypersurface
