module

public import ANNS.ChapterIII.SharpLineInverse

/-! # ANNS III.2.110. Pullback of exterior words by a real diagonal matrix -/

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

open Matrix

open WithFrame.Connection Positivity

set_option backward.defeqAttrib.useBackward true

variable {G R B : Mat n} {γ : Fin n → ℝ}

set_option maxRecDepth 4096

theorem scale_word (s : Side) (b : Fin p → H n) (c : Fin p → ℂ) :
    word s (fun i ↦ c i • b i) = (∏ i,c i) • word s b :=
  ((ιMulti ℂ p).compLinearMap (letter s)).map_smul_univ c b

theorem diag_basis (γ : Fin n → ℝ) (i : Fin n) :
    Pi.basisFun ℂ (Fin n) i ᵥ* diag γ = (γ i : ℂ) • Pi.basisFun ℂ (Fin n) i := by
  rw [Pi.basisFun_apply,single_one_vecMul,diag_row]
  rfl

theorem diag_conj_basis (γ : Fin n → ℝ) (i : Fin n) :
    conj (conj (Pi.basisFun ℂ (Fin n) i) ᵥ* diag γ) =
      (γ i : ℂ) • Pi.basisFun ℂ (Fin n) i := by
  have he : conj (Pi.basisFun ℂ (Fin n) i) = Pi.basisFun ℂ (Fin n) i :=
    congrFun (basis_conj n) i
  rw [he,diag_basis]
  ext j
  by_cases h : j = i <;> simp [Pi.basisFun_apply,h]

def factors (γ : Fin n → ℝ) (J : Index p n) : ℝ := ∏ i,γ (J i)

theorem diagonal_word (γ : Fin n → ℝ) (s : Side) (J : Index p n) :
    back (diag γ) (word s (selector J).row) =
      (factors γ J : ℂ) • word s (selector J).row := by
  rw [back_word,factors,Complex.ofReal_prod,← scale_word]
  congr 1
  funext i
  cases s <;> simp only [selector_row,diag_basis,diag_conj_basis]

theorem diagonal_blade (γ : Fin n → ℝ) (J : Index p n) (K : Index q n) :
    back (diag γ) (blade (code J K)) =
      ((factors γ J * factors γ K : ℝ) : ℂ) • blade (code J K) := by
  rw [blade,← monomial_basis,monomial,map_mul,diagonal_word,diagonal_word,
    smul_mul_assoc,mul_smul_comm,smul_smul,Complex.ofReal_mul]

end ANNS.ChapterIII.Bidegree.FiberHodge
