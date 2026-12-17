module

public import ANNS.ChapterIII.PositiveMatrixCurrent
public import ANNS.ChapterIII.ChangeDensity

/-! # ANNS III.1.6. Locally integrable matrix coefficients with respect to a given measure -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000

namespace ANNS.ChapterIII.Bidegree.MeasureCoefficients

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open MeasureTheory Matrix Positivity OneOne
open scoped ComplexOrder ENNReal NNReal Matrix

variable {U : Opens (H n)} {μ ν : Measure (H n)} {f g : H n → ℂ}

variable {T : Matrix (Fin n) (Fin n) (Current U)} {D : H n → Mat n}

theorem MatrixDensity.semipositive_iff [SigmaFinite μ] (hd : MatrixDensity μ T D)
    (hn : 1 ≤ n) :
    SemipositiveCurrent (Positivity.split hn) singleRow T ↔
      ∀ᵐ x ∂μ.restrict U, (D x).PosSemidef := by
  constructor
  · intro hp
    apply all_directions (denseRange_denseSeq (H n))
    intro m
    exact (hd.line _).nonnegative (positiveLines_of_semipositive hn hp _)
  · intro hp
    apply PositiveVectors.semipositive _ hn
    intro z hz
    apply (hd.quadratic hz).positive
    filter_upwards [hp] with x hx
    rw [value_eq_h]
    exact h_semidef hx _

theorem regular_density [IsLocallyFiniteMeasure μ]
    (hd : ∀ j k, LocallyIntegrableOn (fun x ↦ D x j k) U μ) :
    MatrixDensity μ (regularMatrix μ U D) D :=
  fun j k ↦ ⟨hd j k,regular_apply μ (hd j k)⟩

/-- Local integrability suffices. μ can have atoms or have support smaller than U. -/
theorem regularMatrix_iff [IsLocallyFiniteMeasure μ] (hn : 1 ≤ n)
    (hd : ∀ j k, LocallyIntegrableOn (fun x ↦ D x j k) U μ) :
    SemipositiveCurrent (Positivity.split hn) singleRow (regularMatrix μ U D) ↔
      ∀ᵐ x ∂μ.restrict U, (D x).PosSemidef :=
  (regular_density hd).semipositive_iff hn

theorem dirac_iff (hn : 1 ≤ n) {x : H n} (hx : x ∈ U) (A : Mat n) :
    SemipositiveCurrent (Positivity.split hn) singleRow
      (regularMatrix (Measure.dirac x) U (fun _ ↦ A)) ↔ A.PosSemidef := by
  rw [regularMatrix_iff (μ := Measure.dirac x) (D := fun _ ↦ A) hn (fun _ _ ↦ continuous_const.continuousOn.locallyIntegrableOn
    U.isOpen.measurableSet),ae_restrict_iff' U.isOpen.measurableSet,ae_dirac_eq,eventually_pure]
  exact ⟨fun h ↦ h hx,fun h _ ↦ h⟩

end ANNS.ChapterIII.Bidegree.MeasureCoefficients
