module

public import ANNS.ChapterIII.MonomialProducts

/-! # ANNS III.2.105. Reduction to basis blades of specified bidegree -/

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

open Positivity TensorProduct

theorem type_induction (P : Alg n → Prop)
    (hb : ∀ (J : Index p n) (K : Index q n),P (blade (code J K))) (hz : P 0)
    (ha : ∀ x y,P x → P y → P (x+y)) (hs : ∀ (a : ℂ) x,P x → P (a • x))
    (hv : ofType p q v) : P v := by
  rw [← (exteriorBasis n).sum_repr v]
  apply Finset.sum_induction _ _ ha hz
  intro S _
  obtain ⟨r,s,J,K,rfl⟩ := exterior_decode S
  by_cases h : (r,s) = (p,q)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact hs _ _ (hb J K)
  have ht := LinearMap.mem_ker.mp (outside_degree h J K hv)
  rw [readCoeff_apply,smul_eq_mul,mul_one] at ht
  rw [ht,zero_smul]
  exact hz

theorem degree_blade (J : Index p n) (K : Index q n) : ofType p q (blade (code J K)) := by
  rw [blade,← monomial_basis]
  exact basis_type _ _

theorem cardinal (J : Index p n) (K : Index q n) : (code J K).card = p+q :=
  (ofFinEmbEquiv (joinIndex J K)).property

theorem complement_type (J : Index p n) (K : Index q n) :
    ofType (n-p) (n-q) (blade (code J K)ᶜ) := by
  have hl : leftIndices (code J K)ᶜ = (leftIndices (code J K))ᶜ := by
    ext i
    simp [leftIndices]
  have hr : rightIndices (code J K)ᶜ = (rightIndices (code J K))ᶜ := by
    ext i
    simp [rightIndices]
  obtain ⟨r,s,U,V,he⟩ := exterior_decode (code J K)ᶜ
  rw [← he,left_code,left_code] at hl
  rw [← he,right_code,right_code] at hr
  have h₁ := congrArg Finset.card hl
  have h₂ := congrArg Finset.card hr
  rw [(ofFinEmbEquiv U).property,Finset.card_compl,Fintype.card_fin,
    (ofFinEmbEquiv J).property] at h₁
  rw [(ofFinEmbEquiv V).property,Finset.card_compl,Fintype.card_fin,
    (ofFinEmbEquiv K).property] at h₂
  rw [← he,← h₁,← h₂]
  exact degree_blade U V

end ANNS.ChapterIII.Bidegree.FiberHodge
