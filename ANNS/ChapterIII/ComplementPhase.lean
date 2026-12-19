module

public import ANNS.ChapterIII.MonomialProducts

/-! # ANNS III.2.105. Complementary monomials and the phase of the positive top form -/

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

def phase (S : Idx n) : ℂ := density n (blade Sᶜ * blade S)

theorem phase_unit (S : Idx n) : phase S * conj (phase S) = 1 := by
  obtain ⟨z,hz,he⟩ := sign_mul (show Disjoint Sᶜ S from disjoint_compl_left)
  have hu : Sᶜ ∪ S = Finset.univ := by ext i; simp
  rw [phase,he,hu,map_smul,blade,density_basis,ite_eq_left rfl,smul_eq_mul,Complex.mul_conj]
  rcases hz with rfl|rfl <;> simp [Complex.normSq_eq_norm_sq]

theorem phase_ne (S : Idx n) : phase S ≠ 0 :=
  left_ne_zero_of_mul_eq_one (phase_unit S)

theorem density_right (S T : Idx n) :
    density n (blade Sᶜ * blade T) = if S = T then phase S else 0 := by
  split
  · subst T
    rfl
  · rename_i h
    exact Classical.byContradiction fun e ↦ h ((top_support e).trans (compl_compl _)).symm

theorem density_left (S T : Idx n) :
    density n (blade T * blade Sᶜ) = if S = T then phase Sᶜ else 0 := by
  by_cases h : S = T
  · subst T
    rw [ite_eq_left rfl,phase,compl_compl]
  rw [ite_eq_right h]
  exact Classical.byContradiction fun e ↦ h (compl_inj_iff.mp (top_support e))

theorem complement_sign (S : Idx n) : phase Sᶜ = (-1:ℂ)^S.card * phase S := by
  rw [phase,compl_compl,blades_comm,phase,map_smul,smul_eq_mul]
  have e : Sᶜ.card + S.card = n + n := by
    rw [Finset.card_compl,Fintype.card_fin]
    have h := Finset.card_le_univ S
    rw [Fintype.card_fin] at h
    omega
  have he : (-1:ℂ)^Sᶜ.card = (-1:ℂ)^S.card := by
    apply mul_right_cancel₀ (pow_ne_zero S.card (by norm_num : (-1:ℂ) ≠ 0))
    rw [← pow_add,e,pow_add,← sq,← pow_mul,Nat.mul_comm,pow_mul,neg_one_sq,one_pow,
      ← sq,← pow_mul,Nat.mul_comm S.card,pow_mul,neg_one_sq,one_pow]
  rw [pow_mul,he,← pow_mul]
  congr 1
  rcases Nat.even_or_odd S.card with h|h
  · rw [(h.mul_right _).neg_one_pow,h.neg_one_pow]
  · rw [(h.mul h).neg_one_pow,h.neg_one_pow]

end ANNS.ChapterIII.Bidegree.FiberHodge
