module

public import ANNS.ChapterIII.HardySurface

/-! # ANNS III.1, formulas (114)–(117). Homogeneous blocks and finite truncations -/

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

def block (c : (ι → ℕ) → ℂ) (k : ℕ) (v : W ι) :=
  ∑ a ∈ indices ι k, c a * mono a v

def polynomialSum (c : (ι → ℕ) → ℂ) (T : Finset (ι → ℕ)) (v : W ι) :=
  ∑ a ∈ T, c a * mono a v

def truncation (c : (ι → ℕ) → ℂ) (K : Finset ℕ) (v : W ι) :=
  ∑ k ∈ K, block c k v

def weights (c : (ι → ℕ) → ℂ) (r : ℝ) (a : ι → ℕ) :=
  ‖c a‖ ^ 2 * energy r (mono a)

theorem polynomialSum_energy (c : (ι → ℕ) → ℂ) (T : Finset (ι → ℕ)) (r : ℝ) :
    energy r (polynomialSum c T) = ∑ a ∈ T, weights c r a := by
  let d (a : ι → ℕ) := c a * (r : ℂ) ^ (∑ i, a i)
  have e (z : S ι) : polynomialSum c T (r • z.val) = ∑ a ∈ T, d a * mono a z.val := by
    simp only [polynomialSum,d,mono_real_smul,mul_assoc]
  unfold energy
  simp_rw [e]
  rw [orthogonal_expansion,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  unfold weights energy
  simp_rw [mono_real_smul,norm_mul,mul_pow]
  rw [integral_const_mul]
  unfold d moment
  rw [norm_mul,mul_pow]
  ring

theorem block_energy (c : (ι → ℕ) → ℂ) (k : ℕ) (r : ℝ) :
    energy r (block c k) = ∑ a ∈ indices ι k, weights c r a :=
  polynomialSum_energy _ _ _

theorem formula_116 [Nonempty ι] (c : (ι → ℕ) → ℂ) (k : ℕ) (r : ℝ) :
    energy r (block c k) =
      2 * Real.pi ^ Fintype.card ι * r ^ (2*k + 2*Fintype.card ι - 1) /
        (k + Fintype.card ι - 1).factorial *
        ∑ a ∈ indices ι k, (∏ i, (a i).factorial : ℕ) * ‖c a‖ ^ 2 := by
  rw [block_energy,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha ↦ by
    rw [weights,formula_115,mem_indices.mp ha]
    ring

theorem disjoint_indices (ι : Type) [Fintype ι] (K : Finset ℕ) :
    (K : Set ℕ).PairwiseDisjoint (indices ι) := by
  intro k _ l _ h
  exact Finset.disjoint_left.mpr fun _ ha hb ↦ h ((mem_indices.mp ha).symm.trans (mem_indices.mp hb))

theorem truncation_eq (c : (ι → ℕ) → ℂ) (K : Finset ℕ) :
    truncation c K = polynomialSum c (K.biUnion (indices ι)) := by
  funext x
  rw [polynomialSum,Finset.sum_biUnion (disjoint_indices ι K)]
  rfl

theorem truncation_energy (c : (ι → ℕ) → ℂ) (K : Finset ℕ) (r : ℝ) :
    energy r (truncation c K) = ∑ k ∈ K, energy r (block c k) := by
  rw [truncation_eq,polynomialSum_energy,Finset.sum_biUnion (disjoint_indices ι K)]
  simp_rw [block_energy]

theorem energy_nonneg {r : ℝ} (hr : 0 ≤ r) (f : W ι → ℂ) : 0 ≤ energy r f :=
  mul_nonneg (pow_nonneg hr _) (integral_nonneg fun _ ↦ sq_nonneg _)

theorem energy_mono {r : ℝ} (hr : 0 ≤ r) (c : (ι → ℕ) → ℂ)
    {K L : Finset ℕ} (hKL : K ⊆ L) :
    energy r (truncation c K) ≤ energy r (truncation c L) := by
  rw [truncation_energy,truncation_energy]
  exact Finset.sum_le_sum_of_subset_of_nonneg hKL fun _ _ _ ↦ energy_nonneg hr _

end ANNS.ChapterIII.Hardy
