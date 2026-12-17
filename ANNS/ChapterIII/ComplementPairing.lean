module

public import ANNS.ChapterIII.TopCoefficient

/-! # ANNS III.1, p.373. Detecting exterior coefficients by complementary test vectors -/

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

theorem basis_overlap {R S : Idx n} (h : ¬Disjoint R S) :
    exteriorBasis n R * exteriorBasis n S = 0 :=
  ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun ℂ (Fin (n+n)))
    ⟨R,rfl⟩ ⟨S,rfl⟩ h

theorem basis_union {R S : Idx n} (h : Disjoint R S) :
    ∃ c : ℂ, c ≠ 0 ∧ exteriorBasis n R * exteriorBasis n S = c • exteriorBasis n (R ∪ S) := by
  have he := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun ℂ (Fin (n+n)))
    ⟨R,rfl⟩ ⟨S,rfl⟩ h
  rw [coe_disjUnion,Finset.disjUnion_eq_union] at he
  have hh : ∃ u : ℤˣ, exteriorBasis n R * exteriorBasis n S = u • exteriorBasis n (R ∪ S) := ⟨_,he⟩
  obtain ⟨u,he⟩ := hh
  rcases Int.units_eq_one_or u with h|h
  · exact ⟨1,one_ne_zero,by simpa only [h,one_smul,exteriorBasis] using he⟩
  · exact ⟨-1,by simp,by simpa [h,exteriorBasis,Units.smul_def] using he⟩

theorem density_complement_ne (S : Idx n) :
    density n (exteriorBasis n S * exteriorBasis n Sᶜ) ≠ 0 := by
  obtain ⟨c,hc,he⟩ := basis_union (disjoint_compl_right (a := S))
  rw [he,map_smul,Finset.union_compl,density_basis,ite_eq_left rfl,smul_eq_mul]
  exact mul_ne_zero hc (inv_ne_zero (pow_ne_zero _ I_ne_zero))

theorem density_complement_zero {R S : Idx n} (h : R ≠ S) :
    density n (exteriorBasis n R * exteriorBasis n Sᶜ) = 0 := by
  by_cases hd : Disjoint R Sᶜ
  · have ht : R ∪ Sᶜ ≠ Finset.univ := by
      intro he
      apply h
      ext i
      constructor
      · intro hr
        by_contra hn
        exact Finset.disjoint_left.mp hd hr (Finset.mem_compl.mpr hn)
      · intro hs
        have hi : i ∈ R ∪ Sᶜ := by rw [he]; exact Finset.mem_univ _
        exact (Finset.mem_union.mp hi).resolve_right fun hi ↦ Finset.mem_compl.mp hi hs
    obtain ⟨c,_,he⟩ := basis_union hd
    rw [he,map_smul,density_basis,ite_eq_right ht,smul_zero]
  · rw [basis_overlap hd,map_zero]

/-- The entire exterior algebra is used, so no inequality between degrees is implicit. -/
def complementary (S : Idx n) : Alg n :=
  (density n (exteriorBasis n S * exteriorBasis n Sᶜ))⁻¹ • exteriorBasis n Sᶜ

theorem density_dual (R S : Idx n) :
    density n (exteriorBasis n R * complementary S) = if R = S then 1 else 0 := by
  rw [complementary,mul_smul_comm,map_smul,smul_eq_mul]
  by_cases h : R = S
  · subst R
    rw [ite_eq_left rfl,inv_mul_cancel₀ (density_complement_ne S)]
  · rw [density_complement_zero h,mul_zero,ite_eq_right h]

theorem read_density (v : Alg n) (S : Idx n) :
    density n (v * complementary S) = (exteriorBasis n).coord S v := by
  conv_lhs => rw [← (exteriorBasis n).sum_repr v]
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,density_dual]
  simp

end ANNS.ChapterIII.Bidegree
