module

public import ANNS.ChapterIII.DiagonalPullWords
public import ANNS.ChapterIII.DensityRieszMaps

/-! # ANNS III.2.110. The q-fold products left after top-degree cancellation -/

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

def antiFactor (γ : Fin n → ℝ) (S : Idx n) : ℝ := ∏ i ∈ rightIndices S,γ i

theorem antiFactor_code (γ : Fin n → ℝ) (J : Index p n) (K : Index q n) :
    antiFactor γ (code J K) = factors γ K := by
  rw [antiFactor,right_code]
  change ∏ i ∈ Finset.univ.map K.toEmbedding,γ i = _
  rw [Finset.prod_map]
  rfl

theorem antiFactor_ge (h : ∀ i, 1 ≤ γ i) (S : Idx n) : 1 ≤ antiFactor γ S := by
  unfold antiFactor
  exact Finset.one_le_prod₀ fun i _ ↦ h i

theorem diag_posDef (h : ∀ i,0 < γ i) : (diag γ).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun i ↦ Complex.pos_iff.mpr ⟨h i,rfl⟩

theorem diag_transpose (γ : Fin n → ℝ) : (diag γ)ᵀ = diag γ := by
  simp [diag]

theorem dual_diagonal_blade (h : ∀ i,0 < γ i) (J : Index n n) (K : Index q n) :
    dualMap (diag γ) (blade (code J K)) = (factors γ K : ℂ) • blade (code J K) := by
  rw [dualMap_apply,diag_transpose,diagonal_blade,Complex.ofReal_mul,mul_smul,full_unique J]
  have he : (factors γ (fullIndex n) : ℂ) = (diag γ).det := by
    rw [factors,Complex.ofReal_prod,diag,det_diagonal]
    rfl
  rw [he,inv_smul_smul₀ (diag_posDef h).det_pos.ne']

theorem dual_diagonal_read (h : ∀ i,0 < γ i) (hv : ofType n q v) (S : Idx n) :
    (exteriorBasis n).repr (dualMap (diag γ) v) S =
      (antiFactor γ S : ℂ) * (exteriorBasis n).repr v S := by
  refine type_induction (p := n) (q := q)
    (fun v ↦ (exteriorBasis n).repr (dualMap (diag γ) v) S =
      (antiFactor γ S : ℂ) * (exteriorBasis n).repr v S) ?_ ?_ ?_ ?_ hv
  · intro J K
    rw [dual_diagonal_blade h,map_smul,Finsupp.smul_apply,smul_eq_mul]
    by_cases he : S = code J K
    · subst S
      rw [antiFactor_code]
    simp [blade,he]
  · simp
  · intro x y hx hy
    simp only [map_add,Finsupp.add_apply,hx,hy,mul_add]
  · intro c x hx
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,hx,mul_left_comm c]


theorem antiFactor_pos (h : ∀ i, 0 < γ i) (S : Idx n) : 0 < antiFactor γ S :=
  Finset.prod_pos fun i _ ↦ h i

theorem density_diagonal_read (h : ∀ i,0 < γ i) (hv : ofType n q v) (S : Idx n) :
    (exteriorBasis n).repr (densityMap (diag γ) v) S =
      (antiFactor γ S : ℂ)⁻¹ * (exteriorBasis n).repr v S := by
  have he := dual_diagonal_read h (densityMap_type (diag γ) hv) S
  rw [dual_density (diag_posDef h)] at he
  rw [he,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (antiFactor_pos h S).ne')]

end ANNS.ChapterIII.Bidegree.FiberHodge
