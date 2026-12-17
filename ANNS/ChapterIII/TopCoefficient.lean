module

public import ANNS.ChapterIII.FieldType
public import ANNS.ChapterIII.TopInvariance

/-! # ANNS III.1, p.373. Integration coefficient on the whole exterior algebra -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 610000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent Matrix Positivity
open scoped Matrix ComplexOrder
open scoped TensorProduct

variable {n p q : ℕ}

open OneOne
variable {m k : ℕ}

open Set.powersetCard

abbrev fullIndex (n : ℕ) : Index n n := OrderEmbedding.ofStrictMono id strictMono_id

theorem full_code (n : ℕ) : code (fullIndex n) (fullIndex n) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Fintype.card_fin]
  exact (ofFinEmbEquiv (joinIndex (fullIndex n) (fullIndex n))).property

theorem volume_full (n : ℕ) : volume n = I ^ (n*n) • exteriorBasis n Finset.univ := by
  rw [← full_code,← monomial_basis,← pair_selector]
  have h : (selector (fullIndex n)).row = Pi.basisFun ℂ (Fin n) := funext fun i ↦ selector_row (fullIndex n) i
  rw [h,volume]

/-- Coefficient of the positive volume from III.1.5, zero on all other bidegrees. -/
def density (n : ℕ) : Alg n →ₗ[ℂ] ℂ :=
  (I ^ (n*n))⁻¹ • (exteriorBasis n).coord Finset.univ

theorem density_basis (S : Idx n) : density n (exteriorBasis n S) =
    if S = Finset.univ then (I ^ (n*n))⁻¹ else 0 := by
  simp [density,Module.Basis.coord_apply,Finsupp.single_apply]

theorem density_volume (n : ℕ) : density n (volume n) = 1 := by
  rw [volume_full,map_smul,density_basis,ite_eq_left rfl,smul_eq_mul,
    mul_inv_cancel₀ (pow_ne_zero _ I_ne_zero)]

theorem density_zero {v : Alg n} (hv : ofType p q v) (h : (n,n) ≠ (p,q)) : density n v = 0 := by
  have he := LinearMap.mem_ker.mp (outside_degree h (fullIndex n) (fullIndex n) hv)
  rw [readCoeff_apply,full_code,smul_eq_mul,mul_one] at he
  rw [density,LinearMap.smul_apply,Module.Basis.coord_apply,he,smul_zero]

theorem basis_type (J : Index p n) (K : Index q n) : ofType p q (monomial J K) := pure_mem _ _ _

theorem exterior_induction (P : Alg n → Prop) (hm : ∀ p q (J : Index p n) (K : Index q n),
    P (monomial J K)) (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (r : ℂ) x, P x → P (r • x)) (v : Alg n) : P v := by
  rw [← (exteriorBasis n).sum_repr v]
  apply Finset.sum_induction
  · exact ha
  · exact hz
  · intro i _
    obtain ⟨p,q,J,K,rfl⟩ := exterior_decode i
    rw [← monomial_basis]
    exact hs _ _ (hm p q J K)

theorem full_monomial (J K : Index n n) :
    monomial J K = (I ^ (n*n))⁻¹ • volume n := by
  have h : code J K = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin]
    exact (ofFinEmbEquiv (joinIndex J K)).property
  rw [monomial_basis,h,volume_full,inv_smul_smul₀ (pow_ne_zero _ I_ne_zero)]

end ANNS.ChapterIII.Bidegree
