module

public import ANNS.ChapterI.ManifoldOpenPartitions
public import Mathlib.Topology.Compactness.LocallyFinite

/-! # Relative partitions on arbitrary manifold open covers

The actual weights are smooth on the union, locally vanish outside their
assigned opens, and only finitely many are nonzero on each compact subset
of the union. These are the precise properties needed for LF test spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators Classical

namespace ANNS.ManifoldCoverPartition

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (U : ι → Opens M)

def ambient : Opens M := ⨆ i,U i

structure Partition where
  weight : ι → M → ℂ
  smooth : ∀ i,ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (weight i) (ambient U)
  locally_zero : ∀ i x,x ∈ ambient U → x ∉ U i → weight i=ᶠ[𝓝 x] 0
  finite_compact : ∀ K : Compacts M,(K : Set M) ⊆ ambient U →
    {i | (support (weight i) ∩ (K : Set M)).Nonempty}.Finite
  sum_one : ∀ x,x ∈ ambient U → ∑ᶠ i,weight i x=1

variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

theorem exists_partition : Nonempty (Partition (E := E) U) := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E M
  by_cases hn : (ambient U : Set M).Nonempty
  · obtain ⟨a,ha⟩ := hn
    let W := ambient U
    let : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace E W
    obtain ⟨r,hr,hri⟩ := ManifoldOpenPartitions.open_projection (E := E) W ⟨a,ha⟩
    let O : ι → Set W := fun i ↦ Subtype.val ⁻¹' (U i : Set M)
    have ho : ∀ i,IsOpen (O i) := fun i ↦ (U i).isOpen.preimage continuous_subtypeVal
    have hc : (univ : Set W) ⊆ ⋃ i,O i := by
      intro x _
      obtain ⟨i,hi⟩ := Opens.mem_iSup.mp x.property
      exact mem_iUnion.mpr ⟨i,hi⟩
    obtain ⟨P,hP⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_univ O ho hc
    refine ⟨⟨fun i x ↦ (P i (r x) : ℂ),?_,?_,?_,?_⟩⟩
    · intro i
      exact Complex.ofRealCLM.contMDiff.comp_contMDiffOn ((P i).contMDiff.comp_contMDiffOn hr)
    · intro i x hx hxi
      have hz : r x ∉ tsupport (P i) := by
        intro h
        have hi := hP i h
        rw [hri ⟨x,hx⟩] at hi
        exact hxi hi
      have hrx : ContinuousAt r x := (hr x hx).continuousWithinAt.continuousAt (W.isOpen.mem_nhds hx)
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto hrx] with y hy
      change P i (r y)=0 at hy
      simp only [hy,Complex.ofReal_zero,Pi.zero_apply]
    · intro K hK
      have hf := P.locallyFinite.finite_nonempty_inter_compact
        (K.isCompact.image_of_continuousOn (hr.continuousOn.mono hK))
      apply hf.subset
      rintro i ⟨x,hx,hxK⟩
      refine ⟨r x,?_,⟨x,hxK,rfl⟩⟩
      intro hz
      exact hx (by simp only [hz,Complex.ofReal_zero])
    · intro x _
      rw [finsum_eq_sum_of_support_subset (fun i ↦ (P i (r x) : ℂ)) (s := P.finsupport (r x)) (by
        intro i hi
        apply (P.mem_finsupport (r x)).mpr
        intro hz
        exact hi (by simp only [hz,Complex.ofReal_zero]))]
      rw [← Complex.ofReal_sum,P.sum_finsupport (r x) (mem_univ _),Complex.ofReal_one]
  · refine ⟨⟨0,fun _ ↦ contMDiffOn_const,?_,?_,?_⟩⟩
    · intro i x hx
      exact (hn ⟨x,hx⟩).elim
    · intro K _
      simp
    · intro x hx
      exact (hn ⟨x,hx⟩).elim

def partition : Partition (E := E) U := Classical.choice (exists_partition (E := E) U)

end ANNS.ManifoldCoverPartition
