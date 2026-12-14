module

public import ANNS.ChapterI.FiniteCompactPieces
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Finite smooth compact partitions subordinate to a prescribed manifold cover

The finite compact pieces from I.8.17 are enlarged inside their chart domains.
Mathlib's smooth partition of unity on these open neighborhoods then has
compact support term by term. This is the partition required by I.8.19.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped ContDiff Manifold

namespace ANNS

universe u v w
variable {E : Type v} {M : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {A : Type u}

/-- A finite smooth partition equal to one on K, subordinate to the given cover. -/
structure CompactSmoothPartition (U : A → Set M) (K : Set M) where
  Index : Type u
  finite : Fintype Index
  chart : Index → A
  weight : Index → C^∞⟮𝓘(ℝ,E),M;𝓘(ℝ),ℝ⟯
  compact : ∀ i,HasCompactSupport (weight i)
  subordinate : ∀ i,tsupport (weight i) ⊆ U (chart i)
  sum_eq_one : ∀ x ∈ K,∑ i,weight i x=1

namespace CompactSmoothPartition

instance {U : A → Set M} {K : Set M} (P : CompactSmoothPartition (E := E) U K) :
    Fintype P.Index := P.finite

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- No partition or compact support condition is assumed: both are constructed from the open cover. -/
theorem exists_of_isCompact {U : A → Set M} {K : Set M} (hK : IsCompact K)
    (hU : ∀ i,IsOpen (U i)) (hc : K ⊆ ⋃ i,U i) :
    Nonempty (CompactSmoothPartition (E := E) U K) := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨P⟩ := FiniteCompactPieces.exists_of_isCompact hK hU hc
  choose L hL hPL hLU using fun i : P.Index ↦
    exists_compact_between (P.compact i) (hU (P.chart i)) (fun x hx ↦ (P.subset i hx).2)
  have hcover : K ⊆ ⋃ i,interior (L i) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (P.covers hx)
    exact mem_iUnion.mpr ⟨i,hPL i hi⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) hK.isClosed
    (fun i : P.Index ↦ interior (L i)) (fun _ ↦ isOpen_interior) hcover
  refine ⟨{
    Index := P.Index
    finite := inferInstance
    chart := P.chart
    weight := fun i ↦ ρ i
    compact := fun i ↦ (hL i).of_isClosed_subset (isClosed_tsupport _)
      ((hρ i).trans interior_subset)
    subordinate := fun i ↦ (hρ i).trans (interior_subset.trans (hLU i))
    sum_eq_one := ?_ }⟩
  intro x hx
  exact ρ.sum_finsupport' x hx (Finset.subset_univ _)

end CompactSmoothPartition
end ANNS
