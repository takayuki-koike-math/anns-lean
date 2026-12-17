module

public import ANNS.ChapterIII.TestWedge

/-! # ANNS III.1.7. Pullback on both sets of generators and top-degree comparison -/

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

variable {n p q : ℕ}

variable {κ : Type} [Fintype κ] {m : ℕ}

def splitHol (n : ℕ) : Letters n →ₗ[ℂ] H n where
  toFun u i := u (Fin.castAdd n i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def splitAnti (n : ℕ) : Letters n →ₗ[ℂ] H n where
  toFun u i := u (Fin.natAdd n i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear part of the affine map acts on dz by M and on dz̄ by its conjugate. -/
def cotangent (M : Matrix (Fin n) (Fin m) ℂ) : Letters n →ₗ[ℂ] Letters m :=
  (letter .hol).comp (M.vecMulLinear.comp (splitHol n)) +
    (letter .anti).comp ((M.map (starRingEnd ℂ)).vecMulLinear.comp (splitAnti n))

theorem cotangent_hol (M : Matrix (Fin n) (Fin m) ℂ) (u : H n) :
    cotangent M (letter .hol u) = letter .hol (u ᵥ* M) := by
  have hl : splitHol n (letter .hol u) = u := funext fun _ ↦ Fin.append_left ..
  have hr : splitAnti n (letter .hol u) = 0 := funext fun _ ↦ Fin.append_right ..
  simp only [cotangent,LinearMap.add_apply,LinearMap.comp_apply,hl,hr,map_zero,add_zero]
  rfl

theorem cotangent_anti (M : Matrix (Fin n) (Fin m) ℂ) (u : H n) :
    cotangent M (letter .anti (conj u)) = letter .anti (conj (u ᵥ* M)) := by
  have hl : splitHol n (letter .anti (conj u)) = 0 := funext fun _ ↦ Fin.append_left ..
  have hr : splitAnti n (letter .anti (conj u)) = conj u := funext fun _ ↦ Fin.append_right ..
  simp only [cotangent,LinearMap.add_apply,LinearMap.comp_apply,hl,hr,map_zero,zero_add]
  congr 1
  change conj u ᵥ* M.map (starRingEnd ℂ) = conj (u ᵥ* M)
  ext j
  simp [vecMul,dotProduct,map_sum]

theorem pull_pair (M : Matrix (Fin n) (Fin m) ℂ) (A B : Matrix (Fin p) (Fin n) ℂ) :
    ExteriorAlgebra.map (cotangent M) (pair A.row B.row) = pair (A*M).row (B*M).row := by
  simp only [pair,map_smul,map_mul,word,map_apply_ιMulti,Function.comp_def,
    cotangent_hol,cotangent_anti]
  rfl

theorem pull_ppForm (M : Matrix (Fin n) (Fin m) ℂ)
    (R : κ → Matrix (Fin p) (Fin n) ℂ) (a : Matrix κ κ ℂ) :
    ExteriorAlgebra.map (cotangent M) (ppForm R a) = ppForm (fun j ↦ R j * M) a := by
  simp only [ppForm,map_sum,map_smul,pull_pair]

theorem pull_volume (M : Matrix (Fin n) (Fin p) ℂ)
    (R : κ → Matrix (Fin p) (Fin n) ℂ) (a : Matrix κ κ ℂ) :
    ExteriorAlgebra.map (cotangent M) (ppForm R a) = pullCoeff R a M • volume p := by
  rw [pull_ppForm,ppForm_top]; rfl

theorem lemma_1_7 (R : κ → Matrix (Fin p) (Fin (p+q)) ℂ) (a : Matrix κ κ ℂ) :
    SemipositiveAt q (ppForm R a) ↔
      ∀ M : Matrix (Fin (p+q)) (Fin p) ℂ, ∃ c : ℝ, 0 ≤ c ∧
        ExteriorAlgebra.map (cotangent M) (ppForm R a) = (c:ℂ) • volume p := by
  simp only [semipositive_iff,Positivity.lemma_1_7,nonneg_iff_coeff,pull_volume,
    (volume_injective _).eq_iff]

end ANNS.ChapterIII.Bidegree
