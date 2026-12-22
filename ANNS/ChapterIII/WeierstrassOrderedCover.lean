module

public import ANNS.ChapterIII.WeierstrassCompact

/-! # ANNS III.2.55. Ordering the pieces of a locally finite open cover

Removing the earlier open sets from each closure leaves a compact cover.
All overlaps and all new frontiers lie in the closed union of the original
frontiers. This union has empty interior by local finiteness. The construction
does not impose a choice of compatible triangulations on the overlaps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open Set Filter Topology
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

variable {X J : Type} [TopologicalSpace X] {U : J → Set X}

theorem frontier_union_thin (ho : ∀ j, IsOpen (U j)) (hl : LocallyFinite U) :
    interior (⋃ j, frontier (U j)) = ∅ := by
  have avoid (A : Set J) (ha : A.Finite) :
      ∀ W : Set X, IsOpen W → W.Nonempty → ∃ y ∈ W, ∀ j ∈ A, y ∉ frontier (U j) := by
    induction A,ha using Set.Finite.induction_on with
    | empty =>
      rintro W _ ⟨y,hy⟩
      exact ⟨y,hy,fun _ h => h.elim⟩
    | @insert i A _ _ ih =>
      intro W hW hw
      by_cases hi : (W ∩ U i).Nonempty
      · obtain ⟨y,hy,he⟩ := ih _ (hW.inter (ho i)) hi
        refine ⟨y,hy.1,?_⟩
        rintro j (rfl | hj)
        · exact fun h => h.2 (mem_interior_iff_mem_nhds.mpr ((ho _).mem_nhds hy.2))
        exact he j hj
      obtain ⟨y,hy,he⟩ := ih W hW hw
      refine ⟨y,hy,?_⟩
      rintro j (rfl | hj)
      · exact fun h => hi (mem_closure_iff.mp h.1 W hW hy)
      exact he j hj
  have hlf : LocallyFinite (fun j => frontier (U j)) :=
    hl.closure.subset (fun _ => frontier_subset_closure)
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨x,hx⟩
  obtain ⟨V,hv,hf⟩ := hlf x
  obtain ⟨y,hy,he⟩ := avoid _ hf (interior (⋃ j, frontier (U j)) ∩ interior V)
    (isOpen_interior.inter isOpen_interior) ⟨x,hx,mem_interior_iff_mem_nhds.mpr hv⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (interior_subset hy.1)
  exact he j ⟨y,hj,interior_subset hy.2⟩ hj

variable [T2Space X]

theorem ordered_cover (ho : ∀ j, IsOpen (U j)) (hc : ∀ x, ∃ j, x ∈ U j)
    (hl : LocallyFinite U) (hk : ∀ j, IsCompact (closure (U j))) :
    ∃ (P : J → Set J) (K : J → Set X) (M : Set X),
      (∀ j, K j = closure (U j) \ (⋃ i ∈ P j, U i)) ∧ M = (⋃ j, frontier (U j)) ∧
      (∀ j, IsCompact (K j)) ∧ LocallyFinite K ∧ (∀ x, ∃ j, x ∈ K j) ∧ IsClosed M ∧
      (∀ j k, j ≠ k → K j ∩ K k ⊆ M) ∧ (∀ j, frontier (K j) ⊆ M) := by
  let _ : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  let P : J → Set J := fun j => {i | i < j}
  let K (j : J) := closure (U j) \ (⋃ i ∈ P j, U i)
  let M := ⋃ j, frontier (U j)
  have hK (j : J) : IsCompact (K j) :=
    (hk j).diff (isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i)
  have hlf : LocallyFinite (fun j => frontier (U j)) :=
    hl.closure.subset (fun _ => frontier_subset_closure)
  have hM : IsClosed M := hlf.isClosed_iUnion (fun _ => isClosed_frontier)
  have outside (j : J) (x : X) (hx : x ∈ closure (U j)) (hm : x ∉ M) : x ∈ U j := by
    by_contra hn
    exact hm (mem_iUnion.mpr ⟨j,hx,fun h => hn (interior_subset h)⟩)
  refine ⟨P,K,M,fun _ => rfl,rfl,hK,hl.closure.subset (fun _ => sdiff_subset),?_,hM,?_,?_⟩
  · intro x
    obtain ⟨k,hk'⟩ := hc x
    have hf := hl.point_finite x
    obtain ⟨j,hj,hmin⟩ := hf.toFinset.exists_min_image (fun i => i)
      ⟨k,hf.mem_toFinset.mpr hk'⟩
    refine ⟨j,subset_closure (hf.mem_toFinset.mp hj),?_⟩
    intro h
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp h
    exact (not_lt_of_ge (hmin i (hf.mem_toFinset.mpr hxi))) hi
  · intro j k hjk x hx
    by_contra hm
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hx.2.2 (mem_iUnion₂.mpr ⟨j,h,outside j x hx.1.1 hm⟩)
    exact hx.1.2 (mem_iUnion₂.mpr ⟨k,h,outside k x hx.2.1 hm⟩)
  intro j x hx
  by_contra hm
  have hxK := (hK j).isClosed.frontier_subset hx
  apply hx.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(ho j).mem_nhds (outside j x hxK.1 hm),
    hl.closure.iInter_compl_mem_nhds (fun _ => isClosed_closure) x] with y hy he
  refine ⟨subset_closure hy,?_⟩
  intro h
  obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp h
  have hxi : x ∈ closure (U i) := by
    by_contra hn
    exact (mem_iInter₂.mp he i hn) (subset_closure hyi)
  exact hxK.2 (mem_iUnion₂.mpr ⟨i,hi,outside i x hxi hm⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
