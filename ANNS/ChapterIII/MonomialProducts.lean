module

public import ANNS.ChapterIII.DensityInvariance
public import ANNS.ChapterIII.RadialInsertion
public import ANNS.ChapterIII.GeneratorInduction
public import ANNS.ChapterIII.ScalarBidegree

/-! # ANNS III.2.105. Products in the ordered basis of dz and d-bar z -/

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

abbrev blade (S : Idx n) := exteriorBasis n S

theorem blades (P : Alg n → Prop) (hb : ∀ S : Idx n,P (blade S)) (hz : P 0)
    (ha : ∀ x y,P x → P y → P (x+y)) (hs : ∀ (a : ℂ) x,P x → P (a • x)) (v : Alg n) :
    P v := by
  rw [← (exteriorBasis n).sum_repr v]
  exact Finset.sum_induction _ _ ha hz fun i _ ↦ hs _ _ (hb i)

theorem vanish (h : ¬ Disjoint S T) : blade S * blade T = 0 :=
  basis_mul_of_not_disjoint (Pi.basisFun ℂ (Fin (n+n)))
    (ofCard (rfl : S.card = _)) (ofCard (rfl : T.card = _)) h

theorem sign_mul (h : Disjoint S T) :
    ∃ z : ℂ,(z = 1 ∨ z = -1) ∧ blade S * blade T = z • blade (S ∪ T) := by
  have e := basis_mul_of_disjoint (Pi.basisFun ℂ (Fin (n+n)))
    (ofCard (rfl : S.card = _)) (ofCard (rfl : T.card = _)) h
  rw [coe_disjUnion,Finset.disjUnion_eq_union] at e
  have hu : ∃ σ : ℤˣ,blade S * blade T = σ • blade (S ∪ T) := ⟨_,e⟩
  obtain ⟨σ,e⟩ := hu
  rcases Int.units_eq_one_or σ with rfl|rfl
  · exact ⟨1,.inl rfl,by simpa [Units.smul_def] using e⟩
  · exact ⟨-1,.inr rfl,by simpa [Units.smul_def] using e⟩

theorem blades_comm (S T : Idx n) :
    blade S * blade T = (-1:ℂ)^(T.card*S.card) • (blade T * blade S) := by
  simp only [blade,exteriorBasis,basis_apply,ιMulti_family]
  rw [ιMulti_mul_ιMulti_anticomm,Units.smul_def]
  simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,← Int.cast_smul_eq_zsmul ℂ,
    Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem top_support (h : density n (blade S * blade T) ≠ 0) : T = Sᶜ := by
  by_cases hd : Disjoint S T
  · obtain ⟨z,_,he⟩ := sign_mul hd
    by_cases ht : S ∪ T = Finset.univ
    · ext i
      rw [Finset.mem_compl]
      refine ⟨fun hi hh ↦ Finset.disjoint_left.mp hd hh hi,fun hi ↦ ?_⟩
      have he : i ∈ S ∪ T := ht.symm ▸ Finset.mem_univ i
      exact (Finset.mem_union.mp he).resolve_left hi
    exfalso
    rw [he,map_smul,blade,density_basis,ite_eq_right ht,smul_zero] at h
    exact h rfl
  exfalso
  simp [vanish hd] at h

end ANNS.ChapterIII.Bidegree.FiberHodge
