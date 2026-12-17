module

public import ANNS.ChapterIII.MatrixDensities

/-! # ANNS III.1.6. Quadratic forms against variable C-infinity vectors -/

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

def SmoothVector (U : Opens (H n)) (z : H n → H n) : Prop :=
  ∀ j, ContDiffOn ℝ ∞ (fun x ↦ z x j) U

variable {z : H n → H n}

theorem SmoothVector.product (hz : SmoothVector U z) (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ z x j * conj (z x k)) U :=
  (hz j).mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hz k))

def quadratic (T : Matrix (Fin n) (Fin n) (Current U)) (hz : SmoothVector U z)
    (φ : Test U) : ℂ := ∑ j, ∑ k, T j k (weighted _ (hz.product j k) φ)

def PositiveVectors (T : Matrix (Fin n) (Fin n) (Current U)) : Prop :=
  ∀ (z : H n → H n) (hz : SmoothVector U z), IsPositiveMeasure U (quadratic T hz)

theorem MatrixDensity.quadratic (hd : MatrixDensity μ T D) (hz : SmoothVector U z) :
    Represents U μ (MeasureCoefficients.quadratic T hz) (fun x ↦ value (D x) (z x)) := by
  have hh := Represents.sum_apply fun j ↦ Represents.sum_apply fun k ↦
    (hd j k).multiply_test (hz.product j k)
  convert hh using 1 <;> try rfl
  ext x : 1
  simp only [value,Pi.mul_apply,mul_assoc]

theorem PositiveVectors.semipositive (ht : PositiveVectors T) (hn : 1 ≤ n) :
    SemipositiveCurrent (Positivity.split hn) singleRow T := by
  intro A hA
  exact ht (fun x j ↦ (rows (Positivity.split hn) (singleRow j) (A x)).det)
    (fun j ↦ smooth_detRows _ hA (singleRow j))

theorem MatrixDensity.wedge (hd : MatrixDensity μ T D) (hn : 1 ≤ n)
    {A : H n → Matrix (Fin (n-1)) (Fin n) ℂ} (hA : SmoothRows U A) :
    Represents U μ (currentWedge (Positivity.split hn) singleRow T hA)
      (fun x ↦ wedgeCoeff (Positivity.split hn) singleRow (D x) (A x)) :=
  hd.quadratic (z := fun x j ↦ (rows (Positivity.split hn) (singleRow j) (A x)).det)
    (fun j ↦ smooth_detRows _ hA (singleRow j))

end ANNS.ChapterIII.Bidegree.MeasureCoefficients
