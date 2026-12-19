module

public import ANNS.ChapterIII.RealFrameLetters

/-! # ANNS III.2.96. The paired real frame has positive unit coordinate volume; the complex volume is twice per pair -/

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

theorem eval_matrix (p : ℕ) :
    Matrix.of (fun i j ↦ evalOne (paired p i) (letters p j)) =
      (1 : Matrix (Fin (p * 2)) (Fin (p * 2)) ℂ) := by
  ext a b
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective b
  change evalOne (paired p (index i k)) (letters p (index j l)) =
    (1 : Matrix (Fin (p * 2)) (Fin (p * 2)) ℂ) (index i k) (index j l)
  have hk : k = 0 ∨ k = 1 := by omega
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [letters_left,letters_right,paired_left,paired_right,eval_realLetter,eval_imagLetter]
  all_goals
    by_cases h : i = j <;> simp [index,Matrix.one_apply,e,h,Ne.symm]
  all_goals ring_nf
  simp

theorem pair_index (i : Fin p) (j : Fin 2) (h : i.val * 2 + j.val < p * 2) :
    (⟨i.val * 2 + j.val,h⟩ : Fin (p * 2)) = index i j := by
  apply Fin.ext
  rw [index_val]
  exact congrArg (· + j.val) (Nat.mul_comm i.val 2)

theorem oriented_real (p : ℕ) :
    ιMulti ℂ (p * 2) (letters p) = orientedVolume p := by
  rw [ιMulti_apply,List.ofFn_mul,List.prod_flatten,List.map_ofFn,orientedVolume]
  congr 2
  funext i
  simp only [Function.comp_apply,pair_index]
  simp [List.ofFn_succ,letters_left,letters_right,realLetter_eq,imagLetter_eq]

theorem evaluate_volume (p : ℕ) :
    evaluate (paired p) (volume p) = 2 ^ p := by
  rw [volume_real,← oriented_real,map_smul,evaluate_det,eval_matrix,det_one,smul_eq_mul,mul_one]

end ANNS.ChapterIII.Bidegree.Frame
