module

public import ANNS.ChapterIII.ComplexTangent
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear

/-! # ANNS III.2.57. Complexification of the multilinear coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Gradient

open ComplexTangent Filter Set
open scoped Topology NNReal Classical

variable {n m k : ℕ}

namespace Complexification

abbrev R (n : ℕ) := Fin n → ℝ

def includeReal (n : ℕ) : R n →L[ℝ] H n :=
  ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem includeReal_apply (x : R n) (i : Fin n) : includeReal n x i = x i := rfl

def basis (j : Fin n) : R n := Pi.single j 1

theorem sum_basis (x : R n) : ∑ i, x i • basis i = x := by
  ext i
  simp [basis, Pi.single_apply]

theorem norm_basis (i : Fin n) : ‖basis i‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_) ?_
  · by_cases h : j = i <;> simp [basis,h]
  · simpa [basis] using norm_le_pi_norm (basis i) i

def product (a : Fin k → Fin n) : H n [×k]→L[ℂ] ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap
    (fun i ↦ ContinuousLinearMap.proj (a i))

theorem product_apply (a : Fin k → Fin n) (v : Fin k → H n) :
    product a v = ∏ i, v i (a i) := rfl

def term (P : R n [×k]→L[ℝ] ℝ) : H n [×k]→L[ℂ] ℂ :=
  ∑ a : Fin k → Fin n, (P (fun i ↦ basis (a i)) : ℂ) • product a

theorem term_apply (P : R n [×k]→L[ℝ] ℝ) (v : Fin k → H n) :
    term P v = ∑ a : Fin k → Fin n, (P (fun i ↦ basis (a i)) : ℂ) * ∏ i, v i (a i) := by
  simp [term,product_apply]

theorem restrict_term (P : R n [×k]→L[ℝ] ℝ) (v : Fin k → R n) :
    term P (fun i ↦ includeReal n (v i)) = (P v : ℂ) := by
  have he := P.toMultilinearMap.map_sum (α := fun _ ↦ Fin n) (fun i j ↦ v i j • basis j)
  simp_rw [sum_basis] at he
  rw [term_apply]
  change _ = (P.toMultilinearMap (fun i ↦ v i) : ℂ)
  rw [he,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [P.toMultilinearMap.map_smul_univ (fun i ↦ v i (a i)) (fun i ↦ basis (a i))]
  simp [includeReal_apply,mul_comm]

end Complexification

end ANNS.ChapterIII.Gradient
