module

public import ANNS.ChapterI.GreeneOrthonormal

/-! # Coordinate expansion of the orthonormal form pairing
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open Module ExteriorSymbol
open scoped ComplexConjugate
variable {n p : ℕ}
abbrev IndexTuple (n p : ℕ) := Fin p → Fin n
abbrev ScalarAlt (n p : ℕ) := Chart n [⋀^Fin p]→L[ℝ] ℂ

def slotProduct (B : Hodge.Frame n) (s t : IndexTuple n p) : ℝ :=
  ∏ i,B (s i) (t i)

def entry (a : ScalarAlt n p) (t : IndexTuple n p) : ℂ := a (Pi.basisFun ℝ (Fin n) ∘ t)

theorem expand_alt (a : ScalarAlt n p) (B : Hodge.Frame n) (s : IndexTuple n p) :
    a (B ∘ s) = ∑ t : IndexTuple n p,(slotProduct B s t : ℂ) * entry a t := by
  let G := fun i j ↦ B (s i) j • (Pi.basisFun ℝ (Fin n) j)
  have he : B ∘ s = fun i ↦ ∑ j,G i j := by
    funext i
    exact ((Pi.basisFun ℝ (Fin n)).sum_repr (B (s i))).symm
  rw [he,a.map_sum G]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Complex.real_smul]
  exact a.map_smul_univ (fun i ↦ B (s i) (t i)) (Pi.basisFun ℝ (Fin n) ∘ t)

theorem contract_slots (B : Hodge.Frame n) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j,∑ l,B l i * B l j = A i j) (u v : IndexTuple n p) :
    ∑ s : IndexTuple n p,slotProduct B s u * slotProduct B s v =
      ∏ i,A (u i) (v i) := by
  simp_rw [← h]
  rw [Fintype.prod_sum (κ := fun _ ↦ Fin n)]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Finset.prod_mul_distrib]; rfl

def cometricPair (A : Matrix (Fin n) (Fin n) ℝ) (a b : ScalarAlt n p) :=
  (p.factorial : ℂ)⁻¹ * ∑ u,∑ v,((∏ i,A (u i) (v i) : ℝ) : ℂ) * (entry a u * conj (entry b v))

theorem coefficient_expansion (B : Hodge.Frame n) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j,∑ l,B l i * B l j = A i j) (a b : ScalarAlt n p) :
    coefficientPair B p a b = cometricPair A a b := by
  unfold coefficientPair rawPair cometricPair
  congr 1
  simp only [expand_alt,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← contract_slots B A h u v,Complex.ofReal_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Complex.ofReal_mul]; ring

end ANNS.GreeneWu
