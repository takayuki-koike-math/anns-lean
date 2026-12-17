module

public import ANNS.ChapterIII.Formula93

/-! # ANNS III.1. Each exterior basis vector has a unique bidegree -/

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

def leftIndices (S : Finset (Fin (n+n))) := Finset.univ.filter fun i : Fin n ↦ i.castAdd n ∈ S
def rightIndices (S : Finset (Fin (n+n))) := Finset.univ.filter fun i : Fin n ↦ Fin.natAdd n i ∈ S

theorem separated (i j : Fin n) : i.castAdd n ≠ Fin.natAdd n j := by
  intro h
  have he : i.val = n + j.val := congrArg Fin.val h
  omega

theorem mem_code_iff (J : Index p n) (K : Index q n) (i : Fin (n+n)) :
    i ∈ code J K ↔ i ∈ Set.range (joinIndex J K) :=
  mem_ofFinEmbEquiv_iff_mem_range _ _

@[simp] theorem left_code (J : Index p n) (K : Index q n) :
    leftIndices (code J K) = (ofFinEmbEquiv J).val := by
  ext i
  rw [leftIndices,Finset.mem_filter,and_iff_right (Finset.mem_univ _),
    mem_code_iff]
  refine Iff.trans ?_ (mem_ofFinEmbEquiv_iff_mem_range J i).symm
  constructor
  · rintro ⟨j,hj⟩
    revert hj
    refine Fin.addCases ?_ ?_ j <;> intro a ha
    · rw [join_left] at ha
      exact ⟨a, Fin.castAdd_injective n n ha⟩
    · exact False.elim (separated i (K a) (ha.symm.trans (join_right _ _ _)))
  · rintro ⟨j,rfl⟩; exact ⟨j.castAdd q, join_left _ _ _⟩

@[simp] theorem right_code (J : Index p n) (K : Index q n) :
    rightIndices (code J K) = (ofFinEmbEquiv K).val := by
  ext i
  rw [rightIndices,Finset.mem_filter,and_iff_right (Finset.mem_univ _),
    mem_code_iff]
  refine Iff.trans ?_ (mem_ofFinEmbEquiv_iff_mem_range K i).symm
  constructor
  · rintro ⟨j,hj⟩
    revert hj
    refine Fin.addCases ?_ ?_ j <;> intro a ha
    · exact False.elim (separated (J a) i ((join_left _ _ _).symm.trans ha))
    · rw [join_right] at ha
      exact ⟨a, Fin.ext (Nat.add_left_cancel (show n + (K a).val = n + i.val from
        congrArg Fin.val ha))⟩
  · rintro ⟨j,rfl⟩; exact ⟨Fin.natAdd p j, join_right _ _ _⟩

theorem degree_unique {u v : ℕ} {J : Index p n} {K : Index q n}
    {U : Index u n} {V : Index v n} (h : code J K = code U V) : p = u ∧ q = v := by
  have h₁ := congrArg leftIndices h
  have h₂ := congrArg rightIndices h
  rw [left_code,left_code] at h₁
  rw [right_code,right_code] at h₂
  exact ⟨(ofFinEmbEquiv J).property.symm.trans
    ((congrArg Finset.card h₁).trans (ofFinEmbEquiv U).property),
    (ofFinEmbEquiv K).property.symm.trans
    ((congrArg Finset.card h₂).trans (ofFinEmbEquiv V).property)⟩

theorem exterior_decode (S : Finset (Fin (n+n))) :
    ∃ p q, ∃ (J : Index p n) (K : Index q n), code J K = S := by
  obtain ⟨J,hJ⟩ := ofFinEmbEquiv.surjective
    (⟨leftIndices S,rfl⟩ : Set.powersetCard (Fin n) (leftIndices S).card)
  obtain ⟨K,hK⟩ := ofFinEmbEquiv.surjective
    (⟨rightIndices S,rfl⟩ : Set.powersetCard (Fin n) (rightIndices S).card)
  refine ⟨_,_,J,K,?_⟩
  have l : leftIndices (code J K) = leftIndices S := (left_code _ _).trans (congrArg Subtype.val hJ)
  have r : rightIndices (code J K) = rightIndices S := (right_code _ _).trans (congrArg Subtype.val hK)
  ext i
  refine Fin.addCases ?_ ?_ i <;> intro j
  · simpa [leftIndices] using Finset.ext_iff.mp l j
  · simpa [rightIndices] using Finset.ext_iff.mp r j

end ANNS.ChapterIII.Bidegree
