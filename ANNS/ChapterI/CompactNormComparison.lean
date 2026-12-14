module

public import ANNS.ChapterI.LocalNormComparison

/-! # Uniform bounds for continuous finite-dimensional norms on a compact base -/

@[expose] public section
noncomputable section
open Set Function Topology
open scoped Classical

namespace ANNS.LocalNormComparison

variable {X F : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem uniform_bound (N P : X → F → ℝ)
    (hN : Continuous (fun z : X × F ↦ N z.1 z.2))
    (hP : Continuous (fun z : X × F ↦ P z.1 z.2))
    (hN0 : ∀ x,N x 0=0) (hP0 : ∀ x,P x 0=0)
    (hNs : ∀ x a v,N x (a • v)=|a| * N x v)
    (hPs : ∀ x a v,P x (a • v)=|a| * P x v)
    (hPpos : ∀ x v,v ≠ 0 → 0 < P x v) :
    ∃ c : ℝ,0 < c ∧ ∀ x v,N x v ≤ c*P x v := by
  choose U hU hx c hc hb using locally_uniform_bound N P hN hP hN0 hP0 hNs hPs hPpos
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU (fun x _ ↦ mem_iUnion.mpr ⟨x,hx x⟩)
  let C := (∑ i ∈ s,c i)+1
  have hC : 0 < C := by
    have hn : 0 ≤ ∑ i ∈ s,c i := Finset.sum_nonneg (fun i _ ↦ (hc i).le)
    dsimp [C]
    linarith
  refine ⟨C,hC,?_⟩
  intro x v
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  have hp : 0 ≤ P x v := by
    by_cases hv : v=0
    · rw [hv,hP0]
    · exact (hPpos x v hv).le
  apply (hb i x hxi v).trans
  apply mul_le_mul_of_nonneg_right _ hp
  have hiC := Finset.single_le_sum (fun j _ ↦ (hc j).le) hi
  dsimp [C]
  linarith

end ANNS.LocalNormComparison
