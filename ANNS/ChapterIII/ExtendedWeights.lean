module

public import ANNS.ChapterIII.ExtendedLocalSmooth
public import ANNS.ChapterIII.ExtendedWeightBound
public import ANNS.ChapterI.CompactSmoothPartitions

/-! # ANNS III.2.107, generalizing I.8.63 (RiemannianWeights). A finite smooth partition with controlled charts on the supports of its weights
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ChapterIII.ExtendedCutoff
open Metric Manifold

universe u
open scoped Bundle
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {M : Type u} [EMetricSpace M] [ChartedSpace G M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "I" => 𝓘(ℝ,G)
variable [IsManifold 𝓘(ℝ,G) ∞ M] [IsContinuousRiemannianBundle G (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "F" => TangentSpace I
variable [IsRiemannianManifold 𝓘(ℝ,G) M]

variable [FiniteDimensional ℝ G]
structure Weights (K : Set M) where
  Index : Type u
  fintype : Fintype Index
  w : Index → M → ℝ
  smooth : ∀ i,ContMDiff I 𝓘(ℝ) ∞ (w i)
  nonneg : ∀ i y,0 ≤ w i y
  compact : ∀ i,HasCompactSupport (w i)
  charts : ∀ i,∃ (x : M) (U : Set M),Controlled (G := G) x U ∧ tsupport (w i) ⊆ U
  upper : ∀ y,(∑ i,w i y) ≤ 1
  eq : ∀ y ∈ K,∑ i,w i y = 1

attribute [instance] Weights.fintype

theorem weights [SigmaCompactSpace M] {K : Set M} (hK : IsCompact K) :
    Nonempty (Weights (G := G) K) := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace G M
  choose U ho hx hU using controlled_chart (G := G) (M := M)
  obtain ⟨P⟩ := FiniteCompactPieces.exists_of_isCompact hK ho (fun x _ ↦ mem_iUnion.mpr ⟨x,hx x⟩)
  choose L hL hPL hLU using fun i : P.Index ↦
    exists_compact_between (P.compact i) (ho (P.chart i)) (fun _ h ↦ (P.subset i h).2)
  have hcov : K ⊆ ⋃ i,interior (L i) := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (P.covers hy)
    exact mem_iUnion.mpr ⟨i,hPL i hi⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hK.isClosed
    (fun i : P.Index ↦ interior (L i)) (fun _ ↦ isOpen_interior) hcov
  refine ⟨{ Index := P.Index
            fintype := inferInstance
            w := fun i ↦ ρ i
            smooth := fun i ↦ (ρ i).contMDiff
            nonneg := ρ.nonneg
            compact := fun i ↦ (hL i).of_isClosed_subset (isClosed_tsupport _)
              ((hρ i).trans interior_subset)
            charts := fun i ↦ ⟨P.chart i,_,hU _,(hρ i).trans (interior_subset.trans (hLU i))⟩
            upper := ?_
            eq := fun y hy ↦ ρ.sum_finsupport' y hy (Finset.subset_univ _) }⟩
  intro y
  simpa only [finsum_eq_sum_of_fintype] using ρ.sum_le_one y

end ANNS.ChapterIII.ExtendedCutoff
