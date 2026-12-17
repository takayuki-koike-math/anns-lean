module

public import ANNS.ChapterIII.ExteriorCoefficients

/-! # ANNS III.1. Expansion (93) in the strictly increasing multi-index convention -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent Matrix Positivity
open scoped Matrix ComplexOrder
open scoped TensorProduct

open Set.powersetCard
variable {n p q : ℕ}

open TensorProduct
variable {M : Type} [AddCommGroup M] [Module ℂ M]

theorem form_induction (P : Field M n → Prop)
    (hm : ∀ (m : M) (J : Index p n) (K : Index q n), P (m ⊗ₜ[ℂ] monomial J K))
    (hz : P 0) (ha : ∀ u v, P u → P v → P (u+v))
    (hs : ∀ (c : ℂ) u, P u → P (c • u)) {z} (h : z ∈ forms M n p q) : P z := by
  induction h using Submodule.span_induction with
  | zero => exact hz
  | add x y _ _ hx hy => exact ha _ _ hx hy
  | smul a y _ hy => exact hs _ _ hy
  | mem x hx =>
    obtain ⟨m,r,s,rfl⟩ := hx
    refine word_induction .hol r (fun t ↦ P (m ⊗ₜ[ℂ] (t * word .anti s))) ?_ ?_ ?_ ?_
    · intro J
      refine word_induction .anti s (fun t ↦ P (m ⊗ₜ[ℂ] (word .hol (selector J).row * t)))
        (hm m J) ?_ ?_ ?_
      · simpa using hz
      · intro x y hx hy
        rw [mul_add,tmul_add]
        exact ha _ _ hx hy
      · intro c u hu
        rw [mul_smul_comm,tmul_smul]
        exact hs _ _ hu
    · simpa using hz
    · intro x y hx hy
      rw [add_mul,tmul_add]
      exact ha _ _ hx hy
    · intro c u hu
      rw [smul_mul_assoc,tmul_smul]
      exact hs _ _ hu

theorem write_mem (a : Index p n → Index q n → M) :
    writeCoeffs a ∈ forms M n p q := by
  exact Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦ pure_mem _ _ _

theorem formula_93 {z : Field M n} (hz : z ∈ forms M n p q) :
    ∑ J : Index p n, ∑ K : Index q n, readCoeff J K z ⊗ₜ[ℂ] monomial J K = z := by
  refine form_induction (p := p) (q := q)
    (fun w ↦ ∑ J : Index p n, ∑ K : Index q n, readCoeff J K w ⊗ₜ[ℂ] monomial J K = w)
    ?_ ?_ ?_ ?_ hz
  · intro m U V
    simp [ite_and,ite_tmul]
  · simp
  · intro u v hu hv
    simp only [map_add,add_tmul,Finset.sum_add_distrib,hu,hv]
  · intro c u hu
    simp only [map_smul,← smul_tmul',← Finset.smul_sum,hu]

def coefficientEquiv (M : Type) [AddCommGroup M] [Module ℂ M] (n p q : ℕ) :
    forms M n p q ≃ₗ[ℂ] (Index p n → Index q n → M) where
  toFun z J K := readCoeff J K z.val
  invFun a := ⟨writeCoeffs a,write_mem a⟩
  left_inv z := Subtype.ext (formula_93 z.property)
  right_inv a := funext fun J ↦ funext fun K ↦ read_write a J K
  map_add' _ _ := funext fun J ↦ funext fun K ↦ map_add (readCoeff J K) _ _
  map_smul' _ _ := funext fun J ↦ funext fun K ↦ map_smul (readCoeff J K) _ _

end ANNS.ChapterIII.Bidegree
