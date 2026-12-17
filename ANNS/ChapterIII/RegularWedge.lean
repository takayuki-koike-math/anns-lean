module

public import ANNS.ChapterIII.PositiveDensity
public import ANNS.ChapterIII.WeakPositive

/-! # ANNS III.1.5. Compatibility of exterior multiplication with regular currents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

open MeasureTheory Matrix Positivity
open scoped ComplexOrder Matrix

variable {n p q : ℕ} {Ω : Opens (H n)}

variable (μ : Measure (H n)) [IsLocallyFiniteMeasure μ] {κ : Type} [Fintype κ]
  (b : Fin p ⊕ Fin q ≃ Fin n) (R : κ → Matrix (Fin p) (Fin n) ℂ)
  {a : H n → Matrix κ κ ℂ} {A : H n → Matrix (Fin q) (Fin n) ℂ}

def regularMatrix (Ω : Opens (H n)) (a : H n → Matrix κ κ ℂ) : Matrix κ κ (Current Ω) :=
  Matrix.of fun j k ↦ regular μ Ω (fun x ↦ a x j k)

def SmoothMatrix (Ω : Opens (H n)) (a : H n → Matrix κ κ ℂ) : Prop :=
  ∀ j k, ContDiffOn ℝ ∞ (fun x ↦ a x j k) Ω

omit [Fintype κ] in
theorem regularMatrix_real (ha : SmoothMatrix Ω a) (hr : ∀ x ∈ Ω, (a x).IsHermitian) :
    HermitianCurrent (regularMatrix μ Ω a) := by
  intro j k φ
  have hi (j k) := (ha j k).continuousOn.locallyIntegrableOn (μ := μ) Ω.isOpen.measurableSet
  simp only [regularMatrix, Matrix.of_apply,regular_apply μ (hi _ _),← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω
  · have h : a x k j = conj (a x j k) := ((hr x hx).apply k j).symm
    rw [h,barTest_apply,map_mul]
  · rw [barTest_apply,φ.zero_on_compl hx]
    simp

theorem smooth_wedgeCoeff (ha : SmoothMatrix Ω a) (hA : SmoothRows Ω A) :
    ContDiffOn ℝ ∞ (fun x ↦ wedgeCoeff b R (a x) (A x)) Ω := by
  simp only [wedgeCoeff,value,mul_assoc]
  exact ContDiffOn.sum (fun j _ ↦ ContDiffOn.sum fun k _ ↦
    (ha j k).mul (smooth_weight b hA (R j) (R k)))

theorem regularWedge (ha : SmoothMatrix Ω a) (hA : SmoothRows Ω A) :
    currentWedge b R (regularMatrix μ Ω a) hA =
      ⇑(regular μ Ω (fun x ↦ wedgeCoeff b R (a x) (A x))) := by
  funext φ
  let ψ (j k : κ) := weighted _ (smooth_weight b hA (R j) (R k)) φ
  have hi (j k) := (ha j k).continuousOn.locallyIntegrableOn (μ := μ) Ω.isOpen.measurableSet
  have he (x) : wedgeCoeff b R (a x) (A x) * φ x =
      ∑ j, ∑ k, a x j k * ψ j k x := by
    simp only [ψ,weighted_apply,wedgeCoeff,value,weight,Finset.sum_mul,mul_assoc]
  rw [regular_apply μ ((smooth_wedgeCoeff b R ha hA).continuousOn.locallyIntegrableOn
    Ω.isOpen.measurableSet)]
  simp_rw [he]
  have hh (j k) := regular_integrable μ (hi j k) (ψ j k)
  rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun k _ ↦ hh j k))]
  unfold currentWedge
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ (fun k _ ↦ hh j k)]
  exact Finset.sum_congr rfl fun k _ ↦ regular_apply μ (hi j k) (ψ j k)

end ANNS.ChapterIII.Bidegree
