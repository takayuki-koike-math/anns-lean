module

public import ANNS.ChapterIII.CurrentWeights
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # ANNS III.1.5. Semipositive currents and testing by measures on an open set -/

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

/-- A measure is locally finite **in** Ω. Ambient measures give exactly
this test by restriction, since every test is zero off Ω. -/
def IsPositiveMeasure (Ω : Opens (H n)) (S : Test Ω → ℂ) : Prop :=
  ∃ μ : Measure (H n), LocallyIntegrableOn (fun _ ↦ (1:ℂ)) Ω μ ∧
    ∀ φ : Test Ω, S φ = ∫ x, φ x ∂μ

theorem IsPositiveMeasure.nonneg {S : Test Ω → ℂ} (h : IsPositiveMeasure Ω S)
    (φ : Test Ω) (hφ : ∀ x, 0 ≤ φ x) : 0 ≤ S φ := by
  obtain ⟨μ,_,he⟩ := h
  rw [he]
  exact integral_nonneg hφ

theorem IsPositiveMeasure.conjugate {S : Test Ω → ℂ} (h : IsPositiveMeasure Ω S) (φ : Test Ω) :
    S (barTest φ) = conj (S φ) := by
  obtain ⟨μ,_,he⟩ := h
  rw [he,he, ← integral_conj]
  rfl

variable {κ : Type} [Fintype κ]

/-- Reality of the coefficient matrix in (94), in the basis of increasing indices. -/
def HermitianCurrent (T : Matrix κ κ (Current Ω)) : Prop :=
  ∀ j k (φ : Test Ω), T k j (barTest φ) = conj (T j k φ)

variable (b : Fin p ⊕ Fin q ≃ Fin n) (R : κ → Matrix (Fin p) (Fin n) ℂ)
    (T : Matrix κ κ (Current Ω)) {A : H n → Matrix (Fin q) (Fin n) ℂ}

/-- Pair the top current obtained by wedging with the q variable rows with a test. -/
def currentWedge (hA : SmoothRows Ω A) (φ : Test Ω) : ℂ :=
  ∑ j, ∑ k, T j k (weighted _ (smooth_weight b hA (R j) (R k)) φ)

theorem currentWedge_real (ht : HermitianCurrent T) (hA : SmoothRows Ω A) (φ : Test Ω) :
    currentWedge b R T hA (barTest φ) = conj (currentWedge b R T hA φ) := by
  unfold HermitianCurrent at ht
  simp only [currentWedge,map_sum,← ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  apply TestFunction.ext
  intro x
  simp only [weighted_apply,barTest_apply,weight,map_mul,starRingEnd_self_apply]
  rw [mul_comm (conj _)]

/-- As for forms, positivity is the wedge test on the real subspace. -/
def SemipositiveCurrent : Prop :=
  ∀ (A : H n → Matrix (Fin q) (Fin n) ℂ) (hA : SmoothRows Ω A),
    IsPositiveMeasure Ω (currentWedge b R T hA)

theorem SemipositiveCurrent.nonneg (ht : SemipositiveCurrent b R T)
    (hA : SmoothRows Ω A) (φ : Test Ω) (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ currentWedge b R T hA φ :=
  (ht A hA).nonneg φ hφ

end ANNS.ChapterIII.Bidegree
