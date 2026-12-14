module

public import ANNS.ChapterI.GreeneChartRoom
public import ANNS.ChapterI.GreeneManifoldTests

/-! # A countable locally finite cover by precompact coordinate balls with smooth cutoffs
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

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open Metric
variable {M : Type*} [TopologicalSpace M] {K L U V D : Set M}

variable {n : ℕ} [ChartedSpace (Chart n) M] [IsManifold 𝓘(ℝ,Chart n) ∞ M]

structure RoomCover (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Chart n) M] where
  Index : Type
  countable : Countable Index
  domain : Index → Set M
  room : ∀ i,Room (domain i)
  finite : LocallyFinite domain
  small : ∀ i,IsCompact (closure (domain i))
  level : Index → M → ℝ
  test : ∀ i,Beltrami.Test n (domain i) (level i)
  covers : ∀ x,∃ i, level i x = 1

instance (C : RoomCover n M) : Countable C.Index := C.countable

variable [T2Space M] [SigmaCompactSpace M]
variable (M) in
theorem room_cover (hn : 2 ≤ n) : Nonempty (RoomCover n M) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  let P (x : M) (D : Set M) := Room D ∧ x ∈ D ∧ IsCompact (closure D)
  have hb (x : M) : (𝓝 x).HasBasis (P x) id := by
    constructor
    intro U
    constructor
    · intro hu
      obtain ⟨D,h1,h2,h3,h4⟩ := small_room (EllipticKernel.chart_rank hn) x hu
      exact ⟨D,⟨h1,h2,h4⟩,h3⟩
    · rintro ⟨D,⟨h1,h2,_⟩,h3⟩
      exact mem_of_superset (h1.isOpen.mem_nhds h2) h3
  obtain ⟨ι,c,D,h,hD,hf⟩ := refinement_of_locallyCompact_sigmaCompact_of_nhds_basis hb
  have ho (i) := (h i).1.isOpen
  have hi : Countable ι := countable_univ_iff.mp (hf.countable_univ (fun i ↦ ⟨_,(h i).2.1⟩))
  let e := equivShrink.{0} ι
  let : Countable (Shrink.{0} ι) := Countable.of_equiv ι e
  obtain ⟨F,hF,hc,hs⟩ := exists_iUnion_eq_closed_subset ho hf.point_finite hD
  choose b ht he _ using fun i ↦ Beltrami.cutoff n
    ((h i).2.2.of_isClosed_subset (hc i) ((hs i).trans subset_closure)) (ho i) (hs i)
  refine ⟨⟨Shrink.{0} ι,inferInstance,fun j ↦ D (e.symm j),fun j ↦ (h _).1,
    hf.comp_injective e.symm.injective,fun j ↦ (h _).2.2,fun j ↦ b (e.symm j),fun j ↦ ht _,?_⟩⟩
  intro x
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i,F i by rw [hF]; trivial)
  exact ⟨e i,by simpa only [Equiv.symm_apply_apply] using (he i x hi).eq_of_nhds⟩

end ANNS.GreeneWu
