module

public import ANNS.ChapterIII.RealLaplaceSymbol

/-! # ANNS III.2.114. The transpose of the Laplacian on real test functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open ANNS.EllipticLocal ANNS.CoordinatePDE ANNS.SmoothPartials ANNS.SmoothFields
open ComplexGeometry.Atlas.Paired
open scoped ComplexOrder
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

open ANNS.TestFunctions

theorem diff_zero (L : List (Fin n)) : diff L (fun _ ↦ (0:ℂ)) = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [diff_cons,ih]; ext; simp

theorem lap_transpose_eq (ψ : Fin 1 → Chart n → ℂ) (y : Chart n) :
    transposeSystem (lap n) ψ 0 y = ∑ i : Fin n,diff [i,i] (ψ 0) y := by
  rw [transposeSystem,Fintype.sum_unique]
  change transposeEntry (lap n) 0 0 _ _ = _
  rw [transposeEntry]
  symm
  apply Fintype.sum_of_injective twiceJet twiceJet_injective
  · intro z hz
    simp only [transposeTerm,lap,ite_eq_right hz,zero_mul,diff_zero,Pi.zero_apply,mul_zero]
  · intro i
    rw [transposeTerm]
    simp only [lap_value,one_mul]
    change diff [i,i] (ψ 0) y = (-1:ℂ)^(canonicalWord (twice i)).length *
      diff (canonicalWord (twice i)).reverse (ψ 0) y
    simp [twice_word]

variable {D : Opens (Chart n)}

def directionTest (i : Fin n) : Space D →L[ℂ] Space D :=
  TestFunction.lineDerivCLM ℂ (Pi.basisFun ℝ (Fin n) i)

theorem directionTest_apply (i : Fin n) (φ : Space D) :
    ⇑(directionTest i φ) = fun y ↦ fderiv ℝ φ y (Pi.basisFun ℝ (Fin n) i) := by
  funext y
  rw [directionTest,TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv

def lapTest (φ : Space D) : Space D := ∑ i : Fin n,directionTest i (directionTest i φ)

theorem lap_test_eq (φ : Space D) :
    transposeSystem (lap n) (fun _ ↦ φ) 0 = ⇑(lapTest φ) := by
  funext y
  let e : Space D →ₗ[ℂ] ℂ := ⟨⟨fun ψ ↦ ψ y,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  change _ = e (lapTest φ)
  rw [lap_transpose_eq,lapTest,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = directionTest i (directionTest i φ) y
  rw [directionTest_apply,directionTest_apply]
  rfl

end ANNS.ChapterIII.LocalDolbeault
