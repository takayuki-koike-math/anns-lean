module

public import ANNS.ChapterI.CompactSmoothPartitions
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The square partition used to define the ANNS Sobolev norm

A constructed finite smooth compact partition is normalized to nonnegative
weights whose squares sum to one. Squaring its original weights first also
makes this valid without any sign premise on that input partition.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open Set Function
open scoped ContDiff Manifold

namespace ANNS
universe u v w
variable {E : Type v} {M : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {A : Type u}

structure SquareSmoothPartition (U : A → Set M) where
  Index : Type u
  finite : Fintype Index
  chart : Index → A
  weight : Index → C^∞⟮𝓘(ℝ,E),M;𝓘(ℝ),ℝ⟯
  nonneg : ∀ i x,0 ≤ weight i x
  compact : ∀ i,HasCompactSupport (weight i)
  subordinate : ∀ i,tsupport (weight i) ⊆ U (chart i)
  sum_sq : ∀ x,∑ i,(weight i x)^2=1

namespace SquareSmoothPartition
instance {U : A → Set M} (P : SquareSmoothPartition (E := E) U) : Fintype P.Index := P.finite
end SquareSmoothPartition

namespace CompactSmoothPartition
variable {U : A → Set M} (P : CompactSmoothPartition (E := E) U univ)

def squareDenominator (x : M) : ℝ := ∑ i : P.Index,((P.weight i x)^2)^2

theorem squareDenominator_pos (x : M) : 0 < P.squareDenominator x := by
  classical
  have hn : ∃ i : P.Index,P.weight i x ≠ 0 := by
    by_contra h
    have hz : ∀ i : P.Index,P.weight i x=0 := by simpa using h
    have H := P.sum_eq_one x (mem_univ x)
    simp only [hz,Finset.sum_const_zero] at H
    exact zero_ne_one H
  obtain ⟨i,hi⟩ := hn
  apply Finset.sum_pos'
  · exact fun j _ ↦ sq_nonneg _
  · exact ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero (pow_ne_zero 2 hi)⟩

def squareWeight (i : P.Index) (x : M) : ℝ :=
  (P.weight i x)^2 / Real.sqrt (P.squareDenominator x)

theorem squareWeight_nonneg (i : P.Index) (x : M) : 0 ≤ P.squareWeight i x :=
  div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

theorem squareDenominator_smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ P.squareDenominator := by
  apply contMDiff_finsetSum
  intro i _
  exact ((P.weight i).property.pow 2).pow 2

theorem squareWeight_smooth (i : P.Index) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (P.squareWeight i) := by
  intro x
  have hd := (Real.contDiffAt_sqrt (P.squareDenominator_pos x).ne').comp_contMDiffAt
    (P.squareDenominator_smooth x)
  exact (((P.weight i).property.pow 2) x).div₀ hd
    (Real.sqrt_ne_zero'.mpr (P.squareDenominator_pos x))

theorem squareWeight_tsupport (i : P.Index) : tsupport (P.squareWeight i) ⊆ tsupport (P.weight i) := by
  apply closure_mono
  intro x hx
  by_contra hz
  apply hx
  change (P.weight i x)^2 / Real.sqrt (P.squareDenominator x)=0
  simp only [notMem_support.mp hz,zero_pow (by decide : 2 ≠ 0),zero_div]

theorem sum_squareWeight (x : M) : ∑ i : P.Index,(P.squareWeight i x)^2=1 := by
  simp only [squareWeight,div_pow]
  rw [← Finset.sum_div,Real.sq_sqrt (P.squareDenominator_pos x).le]
  exact div_self (P.squareDenominator_pos x).ne'

def squarePartition : SquareSmoothPartition (E := E) U where
  Index := P.Index
  finite := inferInstance
  chart := P.chart
  weight i := ⟨P.squareWeight i,P.squareWeight_smooth i⟩
  nonneg := P.squareWeight_nonneg
  compact i := (P.compact i).of_isClosed_subset (isClosed_tsupport _) (P.squareWeight_tsupport i)
  subordinate i := (P.squareWeight_tsupport i).trans (P.subordinate i)
  sum_sq := P.sum_squareWeight

end CompactSmoothPartition

namespace SquareSmoothPartition
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [CompactSpace M]

theorem exists_of_open_cover (U : A → Set M) (hU : ∀ i,IsOpen (U i))
    (hc : ∀ x,∃ i,x ∈ U i) : Nonempty (SquareSmoothPartition (E := E) U) := by
  obtain ⟨P⟩ := CompactSmoothPartition.exists_of_isCompact (E := E) isCompact_univ hU
    (fun x _ ↦ mem_iUnion.mpr (hc x))
  exact ⟨P.squarePartition⟩

end SquareSmoothPartition
end ANNS
