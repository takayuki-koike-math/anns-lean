module

public import ANNS.ChapterI.GreeneSigns

/-! # At most n+1 colours, with disjoint open regions in each colour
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

namespace RoomCover
variable {n : ℕ} [ChartedSpace (Chart n) M] (C : RoomCover n M)
variable (u : C.Index → ℝ)


theorem label_unique {P T Q R : Finset C.Index} {x : M}
    (hp : x ∈ C.region u P T) (hq : x ∈ C.region u Q R)
    (he : T.card = R.card) : P = Q ∧ T = R := by
  have ht : T = R := by
    by_contra hn
    have hl : ¬ T ⊆ R := fun h ↦ hn (Finset.eq_of_subset_of_card_le h he.ge)
    have hr : ¬ R ⊆ T := fun h ↦ hn (Finset.eq_of_subset_of_card_le h he.le).symm
    obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hl
    obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hr
    exact (hp.2.2.2.2.2 i hi j hj').not_ge (hq.2.2.2.2.2 j hj i hi').le
  subst R
  refine ⟨?_,rfl⟩
  ext i
  exact ⟨fun h ↦ by_contra fun hn ↦ (hp.2.2.1 i h).not_ge
    (hq.2.2.2.2.1 i (Finset.disjoint_left.mp hp.2.1 h) hn).le,
    fun h ↦ by_contra fun hn ↦ (hq.2.2.1 i h).not_ge
    (hp.2.2.2.2.1 i (Finset.disjoint_left.mp hq.2.1 h) hn).le⟩

theorem regions_cover (hr : C.Regular u) (x : M) :
    ∃ P T : Finset C.Index,T.card ≤ n ∧ x ∈ C.region u P T := by
  classical
  have hp : {i | 0 < C.score u i x}.Finite := (C.finite.point_finite x).subset (by
    intro i hi
    by_contra h
    change 0 < C.score u i x at hi
    rw [C.outside u i h] at hi
    norm_num at hi)
  have ht : {i | C.score u i x = 0}.Finite := (C.finite.point_finite x).subset (by
    intro i hi
    by_contra h
    change C.score u i x = 0 at hi
    rw [C.outside u i h] at hi
    norm_num at hi)
  have he (i) : i ∈ hp.toFinset ↔ 0 < C.score u i x := hp.mem_toFinset
  have hz (i) : i ∈ ht.toFinset ↔ C.score u i x = 0 := ht.mem_toFinset
  obtain ⟨i,hi⟩ := C.positive u x
  refine ⟨hp.toFinset,ht.toFinset,hr _ x (fun j hj ↦ (hz j).mp hj),
    ⟨i,(he i).mpr hi⟩,?_,fun j ↦ (he j).mp,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun j hj h ↦ ((he j).mp hj).ne' ((hz j).mp h)
  · intro j hj
    rw [(hz j).mp hj,abs_zero]
    exact zero_lt_one
  · intro j hj hn
    exact lt_of_le_of_ne (le_of_not_gt (mt (he j).mpr hn)) (mt (hz j).mpr hj)
  · intro j hj k hk
    rw [(hz j).mp hj,abs_zero]
    exact abs_pos.mpr (mt (hz k).mpr hk)

end RoomCover

end ANNS.GreeneWu
