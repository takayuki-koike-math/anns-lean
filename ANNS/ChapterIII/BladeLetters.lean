module

public import ANNS.ChapterIII.MonomialProducts
public import ANNS.ChapterIII.CoordinateDirections

/-! # ANNS III.2.105. Coordinate exterior multiplication, its range and its kernel -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

theorem blade_empty : blade (∅ : Idx n) = 1 := by
  unfold blade exteriorBasis
  rw [basis_apply_ofCard _ (Finset.card_empty),ιMulti_family,ιMulti_zero_apply]

theorem blade_letter (i : Fin (n+n)) : blade ({i} : Idx n) = covector i := by
  let t : Set.powersetCard (Fin (n+n)) 1 := ofCard (Finset.card_singleton i)
  have hi : (ofFinEmbEquiv.symm t) 0 ∈ t.val := by
    have h := (mem_ofFinEmbEquiv_iff_mem_range (ofFinEmbEquiv.symm t)
      (ofFinEmbEquiv.symm t 0)).mpr ⟨0,rfl⟩
    rwa [Equiv.apply_symm_apply] at h
  have he : (ofFinEmbEquiv.symm t) 0 = i := Finset.mem_singleton.mp hi
  change (Pi.basisFun ℂ (Fin (n+n))).ExteriorAlgebra t.val = _
  rw [basis_apply_powersetCard,ιMulti_family,ιMulti_succ_apply,ιMulti_zero_apply,
    mul_one,Function.comp_apply,he]
  rw [Pi.basisFun_apply]
  rfl

theorem missing (hi : i ∉ S) :
    ∃ z : ℂ,(z = 1 ∨ z = -1) ∧ covector i * blade S = z • blade (insert i S) := by
  obtain ⟨z,hz,he⟩ := sign_mul (Finset.disjoint_singleton_left.mpr hi)
  exact ⟨z,hz,by simpa only [blade_letter,Finset.singleton_union] using he⟩

theorem repeated (hi : i ∈ S) : covector i * blade S = 0 := by
  rw [← blade_letter]
  exact vanish fun hd ↦ Finset.disjoint_singleton_left.mp hd hi

theorem insert_letter (i j : Fin (n+n)) (v : Alg n) :
    insertAt i (covector j * v) = (if i = j then v else 0) - covector j * insertAt i v := by
  rw [covector,insert_mul]
  by_cases h : i = j <;> simp [OneOne.e,h]

end ANNS.ChapterIII.Bidegree.FiberHodge
