module

public import ANNS.ChapterIII.SharedSimplices
public import ANNS.ChapterIII.LocallyFinitePanels

/-! # ANNS III.2.55. Gluing aligned triangulations of a locally finite closed cover

The local complexes can be infinite. Their vertex labels must give the same
barycentric coordinates at a common point, and identical coordinates must
represent the same point. Producing charts with these two properties is a
separate compatibility problem for the local triangulation theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X J ι : Type} [TopologicalSpace X] {K : J → Set X}

/-- A locally finite family in each closed piece gives a locally finite family in the ambient
space, provided that the pieces themselves form a locally finite family. -/
private theorem locallyFinite_pieces {A : J → Type} (hl : LocallyFinite K)
    (hk : ∀ j, IsClosed (K j)) (S : ∀ j, A j → Set (K j))
    (hs : ∀ j, LocallyFinite (S j)) :
    LocallyFinite (fun p : Sigma A => Subtype.val '' (S p.1 p.2)) := by
  intro x
  have near (j : J) : ∃ V ∈ 𝓝 x, {a | (S j a ∩ Subtype.val ⁻¹' V).Nonempty}.Finite := by
    by_cases hj : x ∈ K j
    · obtain ⟨W,hw,hf⟩ := hs j ⟨x,hj⟩
      rw [nhds_subtype_eq_comap] at hw
      obtain ⟨V,hv,he⟩ := Filter.mem_comap.mp hw
      refine ⟨V,hv,hf.subset ?_⟩
      rintro a ⟨y,hy,hy'⟩
      exact ⟨y,hy,he hy'⟩
    · refine ⟨(K j)ᶜ,(hk j).isOpen_compl.mem_nhds hj,finite_empty.subset ?_⟩
      rintro a ⟨y,_,hy⟩
      exact (hy y.property).elim
  choose V hv hf using near
  obtain ⟨U,hu,hl'⟩ := hl x
  let L := {j | (K j ∩ U).Nonempty}
  have hm : (⋂ j ∈ L, V j) ∈ 𝓝 x := (Filter.biInter_mem hl').mpr (fun j _ => hv j)
  refine ⟨_,Filter.inter_mem hu hm,(hl'.sigma
    (t := fun j => {a | (S j a ∩ Subtype.val ⁻¹' V j).Nonempty}) (fun j _ => hf j)).subset ?_⟩
  rintro p ⟨_,⟨y,hy,rfl⟩,hyu,hyv⟩
  have hj : p.1 ∈ L := ⟨y.val,y.property,hyu⟩
  exact ⟨hj,y,hy,mem_iInter₂.mp hyv p.1 hj⟩

/-- Agreement on overlaps gives both directions of coordinate compatibility if every
face present in both complexes lies entirely in the overlap. -/
theorem align_of_common_faces (T : ∀ j, Triangulation (K j) ι)
    (agree : ∀ j k (x : K j) (y : K k), x.val = y.val →
      ((T j).homeomorph x).val = ((T k).homeomorph y).val)
    (common : ∀ j k (s : Finset ι), s ∈ (T j).complex.faces → s ∈ (T k).complex.faces →
      CWBridge.patch (T j) s ⊆ Subtype.val ⁻¹' K k) :
    ∀ j k (x : K j) (y : K k), x.val = y.val ↔
      ((T j).homeomorph x).val = ((T k).homeomorph y).val := by
  intro j k x y
  refine ⟨agree j k x y,?_⟩
  intro he
  obtain ⟨s,hs,hx⟩ := exists_face ((T j).homeomorph x).property
  have hy : Carried ((T k).homeomorph y).val s := by
    rw [← he]
    exact hx
  have hs' := hy.mem ((T k).homeomorph y).property
  let z : K k := ⟨x.val,common j k s hs hs' (show x ∈ CWBridge.patch (T j) s from hx.1)⟩
  have hz : z = y :=
    (T k).homeomorph.injective (Subtype.ext ((agree j k x z rfl).symm.trans he))
  exact congrArg Subtype.val hz

variable [T2Space X]

/-- A coordinate-preserving gluing, simultaneous for every locally face-compatible set. -/
theorem glue_cells (hl : LocallyFinite K) (hc : ∀ x, ∃ j, x ∈ K j)
    (hk : ∀ j, IsClosed (K j)) (T : ∀ j, Triangulation (K j) ι)
    (align : ∀ j k (x : K j) (y : K k), x.val = y.val ↔
      ((T j).homeomorph x).val = ((T k).homeomorph y).val) :
    ∃ U : Triangulation X ι,
      (∀ j (x : K j), (U.homeomorph x.val).val = ((T j).homeomorph x).val) ∧
      ∀ S : Set X, (∀ j, OnFaces (T j) (Subtype.val ⁻¹' S)) → OnFaces U S := by
  let P := Σ j, (T j).complex.faces
  let D : P → Type := fun p => ↥(CWBridge.patch (T p.1) p.2.val)
  let : ∀ p, CompactSpace (D p) := fun p => by
    let : CompactSpace ↥(closedFace p.2.val) :=
      isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace _)
    exact (CWBridge.coords (T p.1) p.2.property).symm.compactSpace
  let c (p : P) (u : D p) := ((T p.1).homeomorph u.val).val
  let f (p : P) (u : D p) := u.val.val
  have hC (p : P) : Continuous (c p) :=
    continuous_subtypeVal.comp ((T p.1).homeomorph.continuous.comp continuous_subtypeVal)
  have hr (p : P) : range (c p) = closedFace p.2.val := by
    apply Subset.antisymm
    · rintro _ ⟨u,rfl⟩
      exact u.property
    intro w hw
    obtain ⟨u,hu⟩ := (CWBridge.coords (T p.1) p.2.property).surjective ⟨w,hw⟩
    exact ⟨u,congrArg Subtype.val hu⟩
  have hf (p : P) : Continuous (f p) := continuous_subtypeVal.comp continuous_subtypeVal
  have hloc : LocallyFinite (fun p => range (f p)) := by
    refine (locallyFinite_pieces hl hk (fun j (s : (T j).complex.faces) =>
      CWBridge.patch (T j) s.val) (fun j =>
        (T j).locallyFinite.preimage_continuous (T j).homeomorph.continuous)).subset ?_
    rintro p _ ⟨u,rfl⟩
    exact ⟨u.val,u.property,rfl⟩
  have hcover (x : X) : ∃ p u, f p u = x := by
    obtain ⟨j,hx⟩ := hc x
    obtain ⟨s,hs,hw⟩ := ((T j).homeomorph ⟨x,hx⟩).property
    exact ⟨⟨j,⟨s,hs⟩⟩,⟨⟨x,hx⟩,hw⟩,rfl⟩
  obtain ⟨U,_,hu⟩ := PanelGluing.assemble (D := D) (fun p => p.2.val) c hC hr f hf
    hloc hcover (fun p q u v => align p.1 q.1 u.val v.val)
  have hcoord (j : J) (x : K j) :
      (U.homeomorph x.val).val = ((T j).homeomorph x).val := by
    obtain ⟨s,hs,hw⟩ := ((T j).homeomorph x).property
    exact hu ⟨j,⟨s,hs⟩⟩ ⟨x,hw⟩
  refine ⟨U,hcoord,?_⟩
  intro S hS
  constructor
  · let B (j : J) := (Subtype.val : K j → X) '' (Subtype.val ⁻¹' S)
    have he : S = ⋃ j, B j := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := hc x
        exact mem_iUnion.mpr ⟨j,⟨x,hj⟩,hx,rfl⟩
      intro hx
      obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp hx
      exact hy
    have hb : LocallyFinite B := by
      refine hl.subset ?_
      rintro j _ ⟨x,_,rfl⟩
      exact x.property
    rw [he]
    exact hb.isClosed_iUnion (fun j => (hk j).isClosedMap_subtypeVal _ (hS j).closed)
  rintro x y ⟨s,hx,hy⟩ hxs
  obtain ⟨j,hj⟩ := hc x
  let a : K j := ⟨x,hj⟩
  have hxa : Carried ((T j).homeomorph a).val s := by
    rw [← hcoord]
    exact hx
  have hs := hxa.mem ((T j).homeomorph a).property
  let w : realization (T j).complex := ⟨(U.homeomorph y).val,s,hs,hy.1⟩
  let b := (T j).homeomorph.symm w
  have e : ((T j).homeomorph b).val = (U.homeomorph y).val :=
    congrArg Subtype.val ((T j).homeomorph.apply_symm_apply w)
  have ey : b.val = y := U.homeomorph.injective (Subtype.ext ((hcoord j b).trans e))
  have hb : Carried ((T j).homeomorph b).val s := by
    rw [e]
    exact hy
  have hbs : b.val ∈ S := (hS j).shared (show Shared (T j) a b from ⟨s,hxa,hb⟩) hxs
  exact ey ▸ hbs

end ANNS.ChapterIII.Triangulations.WeierstrassLift
