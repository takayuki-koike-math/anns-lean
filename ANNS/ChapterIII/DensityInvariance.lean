module

public import ANNS.ChapterIII.TopCoefficient

/-! # ANNS III.1, p.373. Jacobian factors and reality of the top coefficient -/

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

theorem density_back (J : Mat n) (v : Alg n) :
    density n (back J v) = (normSq J.det : ℂ) * density n v := by
  refine exterior_induction (fun w ↦ density n (back J w) = (normSq J.det : ℂ) * density n w)
    ?_ (by simp) ?_ ?_ v
  · intro p q R S
    by_cases he : (n,n) = (p,q)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [full_monomial,map_smul,back_volume,map_smul,map_smul,map_smul,density_volume]
      simp only [smul_eq_mul]
      ring
    · rw [density_zero (back_type J (basis_type R S)) he,density_zero (basis_type R S) he,mul_zero]
  · intro x y hx hy
    rw [map_add,map_add,map_add,hx,hy,mul_add]
  · intro c x hx
    rw [map_smul,map_smul,map_smul,hx,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem bar_monomial (J : Index p n) (K : Index q n) :
    barAlg n (monomial J K) = (-1:ℂ)^(p*q) • monomial K J := by
  rw [monomial,map_mul,bar_hol,bar_anti,selector_conj,selector_conj,word_comm .anti .hol,mul_comm q p]
  rfl

theorem density_bar (v : Alg n) : density n (barAlg n v) = conj (density n v) := by
  refine exterior_induction (fun w ↦ density n (barAlg n w) = conj (density n w))
    ?_ (by simp) ?_ ?_ v
  · intro p q R S
    by_cases he : (n,n) = (p,q)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have h : barAlg n (volume n) = volume n := bar_pair _ _
      rw [full_monomial,barAlg_smul,h,map_smul,map_smul,density_volume,smul_eq_mul,smul_eq_mul,
        mul_one,mul_one]
    · have he' : (n,n) ≠ (q,p) := fun h ↦ he (congrArg Prod.swap h)
      rw [bar_monomial,map_smul,density_zero (basis_type S R) he',
        density_zero (basis_type R S) he,smul_zero,map_zero]
  · intro x y hx hy
    rw [map_add,map_add,map_add,hx,hy,map_add]
  · intro c x hx
    rw [barAlg_smul,map_smul,map_smul,hx,smul_eq_mul,smul_eq_mul,map_mul]

end ANNS.ChapterIII.Bidegree
