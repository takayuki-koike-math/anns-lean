module

public import ANNS.ChapterIII.ExteriorCode

/-! # ANNS III.1. Direct decomposition of each exterior degree into bidegrees -/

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
variable {M : Type} [AddCommGroup M] [Module ℂ M] {r : ℕ}

def totalForms (M : Type) [AddCommGroup M] [Module ℂ M] (n r : ℕ) : Submodule ℂ (Field M n) :=
  Submodule.span ℂ {z | ∃ (a : M) (v : Fin r → Letters n), z = a ⊗ₜ[ℂ] ιMulti ℂ r v}

theorem forms_total (M : Type) [AddCommGroup M] [Module ℂ M] (n p q : ℕ) :
    forms M n p q ≤ totalForms M n (p+q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,v,w,rfl⟩
  rw [word,word,ιMulti_mul_ιMulti]
  exact Submodule.subset_span ⟨a,_,rfl⟩

theorem forms_zero_of_large (h : n < p ∨ n < q) :
    forms M n p q = ⊥ := by
  refine eq_bot_iff.mpr fun z hz ↦ ?_
  rw [Submodule.mem_bot,← formula_93 hz]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  have hp : p ≤ n := by simpa using Fintype.card_le_of_injective j j.injective
  have hq : q ≤ n := by simpa using Fintype.card_le_of_injective k k.injective
  omega

theorem outside_degree {u v : ℕ} (h : (p,q) ≠ (u,v)) (J : Index p n) (K : Index q n) :
    forms M n u v ≤ LinearMap.ker (readCoeff J K) := by
  intro z hz
  rw [LinearMap.mem_ker,← formula_93 hz,map_sum]
  apply Finset.sum_eq_zero
  intro U _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro V _
  have he : code U V ≠ code J K := fun e ↦ h (Prod.ext
    (degree_unique e.symm).1 (degree_unique e.symm).2)
  rw [readCoeff_apply,monomial_basis,Module.Basis.repr_self,Finsupp.single_eq_of_ne he.symm,
    zero_smul]

theorem forms_independent (M : Type) [AddCommGroup M] [Module ℂ M] (n : ℕ) :
    iSupIndep (fun d : ℕ × ℕ ↦ forms M n d.1 d.2) := by
  rw [iSupIndep_def]
  rintro ⟨p,q⟩
  apply Submodule.disjoint_def.mpr
  intro z hz hw
  rw [← formula_93 hz]
  refine Finset.sum_eq_zero fun J _ ↦ Finset.sum_eq_zero fun K _ ↦ ?_
  have he : readCoeff J K z = 0 := LinearMap.mem_ker.mp
    ((iSup_le fun d ↦ iSup_le fun h ↦ outside_degree (Ne.symm h) J K) hw)
  rw [he,zero_tmul]

theorem total_decomposition (M : Type) [AddCommGroup M] [Module ℂ M] (n r : ℕ) :
    totalForms M n r = ⨆ (p : ℕ) (q : ℕ) (_ : p+q = r), forms M n p q := by
  refine le_antisymm ?_ (iSup_le fun p ↦ iSup_le fun q ↦ iSup_le fun e ↦
    e ▸ forms_total M n p q)
  apply Submodule.span_le.mpr
  rintro _ ⟨a,v,rfl⟩
  let b := Pi.basisFun ℂ (Fin (n+n))
  have h : ιMulti ℂ r v ∈ Submodule.span ℂ (Set.range (ιMulti_family ℂ r b)) := by
    rw [exteriorPower.ιMulti_family_span_fixedDegree_of_span ℂ (n := r) b.span_eq]
    exact (exteriorPower.ιMulti ℂ r v).property
  rw [SetLike.mem_coe]
  generalize ιMulti ℂ r v = W at h ⊢
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨S,rfl⟩ := hy
    obtain ⟨p,q,J,K,e⟩ := exterior_decode S.val
    have h₁ : p+q = r := (ofFinEmbEquiv (joinIndex J K)).property.symm.trans
      ((congrArg Finset.card e).trans S.property)
    rw [← basis_apply_powersetCard,← e]
    change a ⊗ₜ[ℂ] exteriorBasis n (code J K) ∈ _
    rw [← monomial_basis]
    have hi : forms M n p q ≤ ⨆ (p : ℕ) (q : ℕ) (_ : p+q = r), forms M n p q :=
      le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le h₁ le_rfl))
    exact hi (pure_mem _ _ _)
  | zero => simp
  | add x y _ _ hx hy => rw [tmul_add]; exact Submodule.add_mem _ hx hy
  | smul c y _ hy => rw [tmul_smul]; exact Submodule.smul_mem _ _ hy

end ANNS.ChapterIII.Bidegree
