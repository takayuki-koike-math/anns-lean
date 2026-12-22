module

public import ANNS.ChapterIII.EmbeddedArrangements

/-! # ANNS III.2.55. Finite barycentric coordinates near a point

All faces supported on a fixed finite set of vertices form a compact
subspace. Local finiteness allows it to contain a neighborhood of any
chosen point. Its image in finite coordinates contains every probability
vector with the same support as one of its points.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X ι : Type} [TopologicalSpace X]

def coords (T : Triangulation X ι) (s : Finset ι) (x : X) (i : ↥s) : ℝ :=
  (T.homeomorph x).val i.val

def core (T : Triangulation X ι) (s : Finset ι) : Set X :=
  {x | ∀ i, i ∉ s → (T.homeomorph x).val i = 0}

theorem core_near (T : Triangulation X ι) (x : X) :
    ∃ s : Finset ι, core T s ∈ 𝓝 x := by
  obtain ⟨U,hU,hf⟩ := T.locallyFinite (T.homeomorph x)
  let s := hf.toFinset.biUnion (fun t => t.val)
  refine ⟨s,Filter.mem_of_superset
    (T.homeomorph.continuous.continuousAt.preimage_mem_nhds hU) ?_⟩
  intro y hy i hi
  obtain ⟨t,ht,hw⟩ := (T.homeomorph y).property
  apply hw.2.1
  intro hit
  have hm : (⟨t,ht⟩ : T.complex.faces) ∈ hf.toFinset :=
    hf.mem_toFinset.mpr ⟨T.homeomorph y,hw,hy⟩
  exact hi (Finset.mem_biUnion.mpr ⟨⟨t,ht⟩,hm,hit⟩)

private theorem core_face (T : Triangulation X ι) (s : Finset ι) (x : core T s) :
    ∃ t ∈ T.complex.faces, t ⊆ s ∧ Carried (T.homeomorph x.val).val t := by
  obtain ⟨t,ht,hx⟩ := exists_face (T.homeomorph x.val).property
  refine ⟨t,ht,?_,hx⟩
  intro i hi
  by_contra hn
  exact (hx.2 i hi).ne' (x.property i hn)

theorem core_compact (T : Triangulation X ι) (s : Finset ι) : IsCompact (core T s) := by
  let A := s.powerset.filter (fun t => t ∈ T.complex.faces)
  have eq : core T s = ⋃ t ∈ A, CWBridge.patch T t := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,ht,hsub,h⟩ := core_face T s ⟨x,hx⟩
      exact mem_iUnion₂.mpr
        ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,ht⟩,h.1⟩
    intro hx
    obtain ⟨t,ht,h⟩ := mem_iUnion₂.mp hx
    have sub : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
    exact fun i hi => h.2.1 i (fun hit => hi (sub hit))
  rw [eq]
  apply A.finite_toSet.isCompact_biUnion
  intro t ht
  have h : t ∈ T.complex.faces := (Finset.mem_filter.mp ht).2
  let : CompactSpace ↥(closedFace t) := isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace _)
  exact isCompact_iff_compactSpace.mpr (CWBridge.coords T h).symm.compactSpace

theorem core_embedding (T : Triangulation X ι) (s : Finset ι) :
    IsClosedEmbedding (fun x : core T s => coords T s x.val) := by
  let : CompactSpace ↥(core T s) := isCompact_iff_compactSpace.mp (core_compact T s)
  have hc : Continuous (fun x : core T s => coords T s x.val) :=
    continuous_pi fun i => (continuous_apply i.val).comp
      (continuous_subtypeVal.comp (T.homeomorph.continuous.comp continuous_subtypeVal))
  apply hc.isClosedEmbedding
  intro x y he
  apply Subtype.ext
  apply T.homeomorph.injective
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ s
  · exact congrFun he ⟨i,hi⟩
  exact (x.property i hi).trans (y.property i hi).symm

theorem core_sum (T : Triangulation X ι) (s : Finset ι) (x : core T s) :
    ∑ i, coords T s x.val i = 1 := by
  obtain ⟨_,_,hsub,hx⟩ := core_face T s x
  exact (Finset.sum_coe_sort s (T.homeomorph x.val).val).trans
    (closedFace_mono hsub hx.1).2.2

theorem core_nonneg (T : Triangulation X ι) (s : Finset ι) (x : core T s) (i : ↥s) :
    0 ≤ coords T s x.val i := by
  obtain ⟨_,_,_,hx⟩ := core_face T s x
  exact hx.1.1 i.val

theorem core_range (T : Triangulation X ι) (s : Finset ι) (x : core T s)
    (w : ↥s → ℝ) (hw : ∑ i, w i = 1)
    (he : ∀ i, 0 < coords T s x.val i ↔ 0 < w i) (hn : ∀ i, 0 ≤ w i) :
    ∃ y : core T s, coords T s y.val = w := by
  obtain ⟨t,ht,hsub,hx⟩ := core_face T s x
  let q (i : ι) := if h : i ∈ s then w ⟨i,h⟩ else 0
  have hq (i : ↥s) : q i.val = w i := by simp [q]
  have hz (i : ι) (hi : i ∉ t) : q i = 0 := by
    by_cases h : i ∈ s
    · have he' : ¬ 0 < w ⟨i,h⟩ := fun hp =>
        ((he ⟨i,h⟩).mpr hp).ne' (hx.1.2.1 i hi)
      exact (hq ⟨i,h⟩).trans (le_antisymm (not_lt.mp he') (hn _))
    simp [q,h]
  have hm : q ∈ closedFace t := by
    refine ⟨?_,hz,?_⟩
    · intro i
      unfold q
      split
      · exact hn _
      exact le_rfl
    rw [Finset.sum_subset hsub (fun i _ hi => hz i hi), ← Finset.sum_coe_sort s q]
    simp only [hq,hw]
  let u : realization T.complex := ⟨q,t,ht,hm⟩
  have val : (T.homeomorph (T.homeomorph.symm u)).val = q :=
    congrArg Subtype.val (T.homeomorph.apply_symm_apply u)
  have mem : T.homeomorph.symm u ∈ core T s := by
    intro i hi
    rw [val]
    exact hz i (fun h => hi (hsub h))
  refine ⟨⟨_,mem⟩,?_⟩
  funext i
  change (T.homeomorph (T.homeomorph.symm u)).val i.val = w i
  rw [val,hq]

theorem core_shared {T : Triangulation X ι} {s : Finset ι} (x y : core T s)
    (he : ∀ i, 0 < coords T s x.val i ↔ 0 < coords T s y.val i) : Shared T x.val y.val := by
  obtain ⟨t,_,ht,hx⟩ := core_face T s x
  obtain ⟨u,_,hu,hy⟩ := core_face T s y
  have eq : t = u := by
    ext i
    constructor
    · intro hi
      by_contra h
      exact ((he ⟨i,ht hi⟩).mp (hx.2 i hi)).ne' (hy.1.2.1 i h)
    intro hi
    by_contra h
    exact ((he ⟨i,hu hi⟩).mpr (hy.2 i hi)).ne' (hx.1.2.1 i h)
  subst u
  exact ⟨t,hx,hy⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
