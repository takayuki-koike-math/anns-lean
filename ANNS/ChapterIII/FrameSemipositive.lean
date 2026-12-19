module

public import ANNS.ChapterIII.PairedEvaluation

/-! # ANNS III.2.96. Restriction of a weakly semipositive form to a complex plane and the determinant formula for elementary products -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open TensorProduct

theorem recover {v : Alg n} (hv : ofType p p v) :
    ∃ A : Matrix (Index p n) (Index p n) ℂ,ppForm selector A = v := by
  have e := congrArg (TensorProduct.lid ℂ (Alg n)) (formula_93 hv)
  simp only [map_sum,lid_tmul,readCoeff_apply,smul_eq_mul,mul_one,one_smul] at e
  refine ⟨Matrix.of (fun i j ↦ (exteriorBasis n).repr v (code i j) / I^(p*p)),?_⟩
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro i _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pair_selector,Matrix.of_apply,smul_smul,div_mul_cancel₀ _ (pow_ne_zero _ I_ne_zero)]

theorem semipositive (hp : p ≤ n) (L : H p →L[ℂ] H n) {v : Alg n}
    (hv : ofType p p v) (hs : SemipositiveAt (n - p) v) :
    0 ≤ realize (p * 2) v (fun i ↦ L (paired p i)) := by
  obtain ⟨A,rfl⟩ := recover hv
  obtain ⟨r,hr,he⟩ := (lemma_1_7_coordinates hp A).mp hs (LinearMap.toMatrix' L.toLinearMap)
  rw [complex_density,back,he,map_smul,density_volume,smul_eq_mul,mul_one]
  exact mul_nonneg (pow_nonneg (by norm_num) _) ((nonneg_iff_coeff _).mpr ⟨r,hr,rfl⟩)

theorem pair_value (L : H p →L[ℂ] H n) (A : Matrix (Fin p) (Fin n) ℂ) :
    realize (p * 2) (pair A.row A.row) (fun i ↦ L (paired p i)) =
      (2 : ℂ)^p * (normSq (A * LinearMap.toMatrix' L.toLinearMap).det : ℂ) := by
  rw [complex_density,back,pull_pair,pair_det,Complex.mul_conj,map_smul,density_volume,
    smul_eq_mul,mul_one]

end ANNS.ChapterIII.Bidegree.Frame
