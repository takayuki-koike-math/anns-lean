module

public import ANNS.ChapterIII.HardyBlocks
public import Mathlib.Analysis.Analytic.Basic

/-! # ANNS III.1, formulas (111)–(112). From multilinear Taylor terms to ordinary monomials -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

def counts {k : ℕ} (j : Fin k → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun p ↦ j p = i).card

theorem counts_mem {k : ℕ} (j : Fin k → ι) : counts j ∈ indices ι k := by
  apply mem_indices.mpr
  simpa [counts] using (Finset.sum_fiberwise Finset.univ j (fun _ ↦ (1 : ℕ)))

theorem mono_counts {k : ℕ} (j : Fin k → ι) (x : W ι) :
    mono (counts j) x = ∏ p, x (j p) := by
  rw [← Finset.prod_fiberwise Finset.univ j (fun p ↦ x (j p))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  unfold counts
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]

def vector (i : ι) : W ι := EuclideanSpace.single i 1

theorem sum_coordinates (x : W ι) : ∑ i, x i • vector i = x := by
  ext i
  simp [vector,Pi.single_apply]

def termCoefficient {k : ℕ} (P : (W ι) [×k]→L[ℂ] ℂ) (a : ι → ℕ) : ℂ :=
  ∑ j : Fin k → ι with counts j = a, P (fun p ↦ vector (j p))

theorem block_termCoefficient {k : ℕ} (P : (W ι) [×k]→L[ℂ] ℂ) (x : W ι) :
    block (termCoefficient P) k x = P (fun _ ↦ x) := by
  have he := P.toMultilinearMap.map_sum (α := fun _ ↦ ι) (fun _ i ↦ x i • vector i)
  simp_rw [sum_coordinates] at he
  refine Eq.trans ?_ he.symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := counts) (t := indices ι k)
    (s := Finset.univ) (fun j _ ↦ counts_mem j)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [termCoefficient,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← (Finset.mem_filter.mp hj).2,mono_counts,P.toMultilinearMap.map_smul_univ
    (fun p ↦ x (j p)) (fun p ↦ vector (j p))]
  simp [mul_comm]

def coefficients (P : FormalMultilinearSeries ℂ (W ι) ℂ) (a : ι → ℕ) :=
  termCoefficient (P (∑ i, a i)) a

theorem block_coefficients (P : FormalMultilinearSeries ℂ (W ι) ℂ) (k : ℕ) (x : W ι) :
    block (coefficients P) k x = P k (fun _ ↦ x) := by
  rw [← block_termCoefficient]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [coefficients,mem_indices.mp ha]

theorem block_smul (c : (ι → ℕ) → ℂ) (k : ℕ) (t : ℂ) (v : W ι) :
    block c k (t • v) = t ^ k * block c k v := by
  rw [block,block,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [mono_smul,mem_indices.mp ha,mul_left_comm]

end ANNS.ChapterIII.Hardy
