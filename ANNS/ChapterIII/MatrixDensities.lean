module

public import ANNS.ChapterIII.ConstantWedge

/-! # ANNS III.1.6. Taking finite sums and the matrix quadratic form in a common measure -/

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

theorem Represents.sum_apply {ι : Type} [Fintype ι] {S : ι → Test U → ℂ} {a : ι → H n → ℂ}
    (hs : ∀ i, Represents U μ (S i) (a i)) :
    Represents U μ (fun φ ↦ ∑ i, S i φ) (fun x ↦ ∑ i, a i x) := by
  have h := Represents.sum (a := S) (b := a) Finset.univ (fun i _ ↦ hs i)
  convert h using 1 <;> ext y : 1 <;> rw [Finset.sum_apply]

def MatrixDensity (μ : Measure (H n)) (T : Matrix (Fin n) (Fin n) (Current U))
    (D : H n → Mat n) : Prop :=
  ∀ i j, Represents U μ (T i j) (fun x ↦ D x i j)

variable {T : Matrix (Fin n) (Fin n) (Current U)} {D : H n → Mat n}

theorem MatrixDensity.line (hd : MatrixDensity μ T D) (v : H n) :
    Represents U μ (fun φ ↦ value (matrixOf T φ) v) (fun x ↦ value (D x) v) := by
  have hh := Represents.sum_apply fun i ↦ Represents.sum_apply fun j ↦
    (hd i j).smul (v i * conj (v j))
  convert hh using 1 <;> ext x : 1 <;>
    simp only [value,matrixOf,of_apply,Pi.smul_apply,smul_eq_mul] <;>
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end ANNS.ChapterIII.Bidegree.MeasureCoefficients
