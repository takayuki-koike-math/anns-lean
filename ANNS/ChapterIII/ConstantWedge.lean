module

public import ANNS.ChapterIII.DensitiesPositive
public import ANNS.ChapterIII.OnePositive

/-! # ANNS III.1.6. From current positivity to measure tests on all constant planes -/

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

variable {κ : Type} [Fintype κ]

def matrixOf (T : Matrix κ κ (Current U)) (φ : Test U) : Matrix κ κ ℂ :=
  Matrix.of fun j k ↦ T j k φ

theorem constant_wedge (b : Fin p ⊕ Fin q ≃ Fin n) (R : κ → Matrix (Fin p) (Fin n) ℂ)
    (T : Matrix κ κ (Current U)) (A : Matrix (Fin q) (Fin n) ℂ) (φ : Test U) :
    currentWedge b R T (A := fun _ ↦ A) (fun _ _ ↦ contDiffOn_const) φ =
      wedgeCoeff b R (matrixOf T φ) A := by
  unfold currentWedge wedgeCoeff value
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  let c := (rows b (R j) A).det * conj (rows b (R k) A).det
  have he : weighted _ (smooth_weight b (A := fun _ ↦ A) (Ω := U)
      (fun _ _ ↦ contDiffOn_const) (R j) (R k)) φ = c • φ :=
    TestFunction.ext fun _ ↦ rfl
  rw [he,map_smul,smul_eq_mul]
  simp only [matrixOf,of_apply,c]
  ring

theorem zero_positive (U : Opens (H n)) : IsPositiveMeasure U 0 :=
  (Represents.zero U 0).positive (by simp)

theorem constant_pull (b : Fin p ⊕ Fin q ≃ Fin n) (R : κ → Matrix (Fin p) (Fin n) ℂ)
    {T : Matrix κ κ (Current U)} (ht : SemipositiveCurrent b R T)
    (M : Matrix (Fin n) (Fin p) ℂ) :
    IsPositiveMeasure U (fun φ ↦ pullCoeff R (matrixOf T φ) M) := by
  by_cases hl : LinearIndependent ℂ M.col
  · obtain ⟨A,r,_,he⟩ := pull_as_wedge b M hl
    have h := scale_positive (ht (fun _ ↦ A) (fun _ _ ↦ contDiffOn_const)) r
    convert h using 1
    ext φ : 1
    rw [Pi.smul_apply,smul_eq_mul,constant_wedge]
    simp only [pullCoeff,wedgeCoeff,value,he,Finset.mul_sum,map_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · convert zero_positive U using 1
    ext φ : 1
    simp [pullCoeff,minors_zero hl,value]

def PositiveLines (T : Matrix (Fin n) (Fin n) (Current U)) : Prop :=
  ∀ z : H n, IsPositiveMeasure U (fun φ ↦ value (matrixOf T φ) z)

theorem positiveLines_of_semipositive (hn : 1 ≤ n) {T : Matrix (Fin n) (Fin n) (Current U)}
    (ht : SemipositiveCurrent (Positivity.split hn) singleRow T) : PositiveLines T := by
  intro z
  simpa only [pullCoeff,singleRow_det,of_apply] using
    constant_pull _ _ ht (Matrix.of fun i _ ↦ z i)

end ANNS.ChapterIII.Bidegree.MeasureCoefficients
