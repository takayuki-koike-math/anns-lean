module

public import ANNS.ChapterIII.MatrixCurrentEquiv

/-! # ANNS III.1, p.373. Invariance of semipositive currents with variable tests -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000

set_option synthInstance.maxHeartbeats 160000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {U V : Opens (H n)} {x : H n} {F G : H n → H n}

open Matrix Positivity

open Transport

variable {A : H n → Matrix (Fin q) (Fin n) ℂ}

theorem NonnegativeTests.pull (h : Biholomorphic F G U V) {T : Field (Current V) n}
    (ht : NonnegativeTests q T) : NonnegativeTests q (pullCurrent h T) := by
  intro A hA
  have hp := (ht _ (hA.pulled h.symm)).transport h
  simp only [pullCurrent_action,rowTest_pull]
  exact hp

theorem nonnegativeTests_iff (h : Biholomorphic F G U V) (T : Field (Current V) n) :
    NonnegativeTests q (pullCurrent h T) ↔ NonnegativeTests q T := by
  refine ⟨fun ht ↦ ?_,NonnegativeTests.pull h⟩
  simpa only [pullCurrent_cancel h.symm] using ht.pull h.symm

def pullCoeffs (h : Biholomorphic F G U V) (T : Coeffs V p) : Coeffs U p :=
  coefficients p (pullCurrent h (matrixCurrent selector T))

theorem pullCoeffs_eq (h : Biholomorphic F G U V) (T : Coeffs V p) :
    matrixCurrent selector (pullCoeffs h T) = pullCurrent h (matrixCurrent selector T) :=
  matrixCurrent_recover (pullCurrent_mem h (matrixCurrent_type selector T))

theorem pullCoeffs_cancel (h : Biholomorphic F G U V) (T : Coeffs U p) :
    pullCoeffs h (pullCoeffs h.symm T) = T := by
  apply matrixCurrent_injective U p
  dsimp only
  rw [pullCoeffs_eq,pullCoeffs_eq,pullCurrent_cancel]

theorem pullCoeffs_real (h : Biholomorphic F G U V) (T : Coeffs V p) :
    HermitianCurrent (pullCoeffs h T) ↔ HermitianCurrent T := by
  rw [← matrixCurrent_real,← matrixCurrent_real T,pullCoeffs_eq,pullCurrent_real]

theorem pullCoeffs_semipositive (b : Fin p ⊕ Fin q ≃ Fin n)
    (h : Biholomorphic F G U V) (T : Coeffs V p) :
    SemipositiveCurrent b selector (pullCoeffs h T) ↔ SemipositiveCurrent b selector T := by
  rw [← nonnegative_iff,← nonnegative_iff b selector T,pullCoeffs_eq,nonnegativeTests_iff]

/-- Both the real condition and the test by a locally finite measure on the given open set. -/
theorem semipositive_current_iff (b : Fin p ⊕ Fin q ≃ Fin n)
    (h : Biholomorphic F G U V) (T : Coeffs V p) :
    (HermitianCurrent (pullCoeffs h T) ∧ SemipositiveCurrent b selector (pullCoeffs h T)) ↔
      HermitianCurrent T ∧ SemipositiveCurrent b selector T := by
  rw [pullCoeffs_real,pullCoeffs_semipositive]

theorem form_positivity_iff (h : Biholomorphic F G U V) (v : Field (Scalar V) n) (q : ℕ) :
    (∀ x ∈ U, SemipositiveAt q (evaluate U x ((from_chart h).pullForm v))) ↔
      (∀ y ∈ V, SemipositiveAt q (evaluate V y v)) := by
  have hi : ∀ x ∈ U, SemipositiveAt q (evaluate U x ((from_chart h).pullForm v)) ↔
      SemipositiveAt q (evaluate V (F x) v) := by
    intro y hy
    rw [Substitution.pullForm_apply _ _ hy]
    exact (pointwise_invariants h hy (evaluate V (F y) v) (n-q) q).2.1
  constructor
  · intro hp y hy
    simpa only [h.right hy] using (hi _ (h.invMap hy)).mp (hp _ (h.invMap hy))
  · exact fun hp y hy ↦ (hi _ hy).mpr (hp _ (h.map hy))

end ANNS.ChapterIII.Bidegree
