module

public import ANNS.ChapterIII.ExteriorFrame
public import ANNS.ChapterIII.ExteriorBidegree

/-! # ANNS III.1. Reading the unique coefficients of (93) with values in any module -/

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

theorem word_induction (s : Side) (r : Fin p → H n)
    (P : Alg n → Prop) (hm : ∀ J : Index p n, P (word s (selector J).row))
    (hz : P 0) (ha : ∀ u v, P u → P v → P (u+v))
    (hs : ∀ (c : ℂ) u, P u → P (c • u)) : P (word s r) := by
  let b := Pi.basisFun ℂ (Fin n)
  have h : ιMulti ℂ p r ∈ Submodule.span ℂ (Set.range (ιMulti_family ℂ p b)) := by
    rw [exteriorPower.ιMulti_family_span_fixedDegree_of_span ℂ (n := p) b.span_eq]
    exact (exteriorPower.ιMulti ℂ p r).property
  rw [word,← ExteriorAlgebra.map_apply_ιMulti]
  generalize ιMulti ℂ p r = W at h ⊢
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t,rfl⟩ := hy
    rw [ιMulti_family,ExteriorAlgebra.map_apply_ιMulti]
    have e : b ∘ ⇑(ofFinEmbEquiv.symm t) = (selector (ofFinEmbEquiv.symm t)).row :=
      funext fun i ↦ (selector_row _ i).symm
    rw [e]
    exact hm _
  | zero => rw [map_zero]; exact hz
  | add x y _ _ hx hy => rw [map_add]; exact ha _ _ hx hy
  | smul a y _ hy => rw [map_smul]; exact hs _ _ hy

def readCoeff (J : Index p n) (K : Index q n) : Field M n →ₗ[ℂ] M :=
  (TensorProduct.rid ℂ M).toLinearMap.comp
    (TensorProduct.map LinearMap.id ((exteriorBasis n).coord (code J K)))

theorem readCoeff_apply (J : Index p n) (K : Index q n) (m : M) (w : Alg n) :
    readCoeff J K (m ⊗ₜ[ℂ] w) = (exteriorBasis n).repr w (code J K) • m := by
  rw [readCoeff,LinearMap.comp_apply,map_tmul]
  exact TensorProduct.rid_tmul _ _

@[simp] theorem readCoeff_basic (J U : Index p n) (K V : Index q n) (m : M) :
    readCoeff J K (m ⊗ₜ[ℂ] monomial U V) = if J = U ∧ K = V then m else 0 := by
  rw [readCoeff_apply,monomial_basis,Module.Basis.repr_self,Finsupp.single_apply]
  simp [code_eq,ite_smul,eq_comm]

def writeCoeffs (a : Index p n → Index q n → M) : Field M n :=
  ∑ j, ∑ k, a j k ⊗ₜ[ℂ] monomial j k

@[simp] theorem read_write (a : Index p n → Index q n → M) (J : Index p n) (K : Index q n) :
    readCoeff J K (writeCoeffs a) = a J K := by
  simp [writeCoeffs,map_sum,ite_and]

end ANNS.ChapterIII.Bidegree
