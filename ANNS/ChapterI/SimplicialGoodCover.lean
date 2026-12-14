module

public import ANNS.ChapterI.SimplicialCoordinates

/-! # The open-star good cover in the coordinate model of I.7.20

The proof allows infinitely many vertices and uses local finiteness only for
the resulting cover. Every nonempty finite intersection is the star of the
corresponding face; its contractibility was proved by straight-line contraction.
The unimplemented bridge is from ANNS's arbitrary CW triangulation atlas to
this barycentric coordinate realization with locally finite closed faces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped Classical

namespace ANNS.SimplicialStars

variable {ι : Type*} (K : PreAbstractSimplicialComplex ι)

def Vertex := {i : ι // ({i} : Finset ι) ∈ K.faces}

def vertexStar (v : Vertex K) : Set (realization K) := star K {v.val}

theorem isOpen_star (s : Finset ι) : IsOpen (star K s) := by
  have h : star K s = ⋂ i ∈ s, {x : realization K | 0 < x.val i} := by ext; simp [star]
  rw [h]
  exact s.finite_toSet.isOpen_biInter (fun i _ ↦
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtypeVal))

theorem star_nonempty_iff {s : Finset ι} (hs : s.Nonempty) :
    (star K s).Nonempty ↔ s ∈ K.faces := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨t,ht,hxt⟩ := x.property
    exact (K.isRelLowerSet_faces ht).2 (star_vertices_in_face ⟨x.property,hx⟩ hxt) hs
  · intro hf
    exact ⟨⟨barycenter s,⟨s,hf,barycenter_mem s hs⟩⟩,fun _ hi ↦ barycenter_pos hs hi⟩

theorem star_empty_or_contractible {s : Finset ι} (hs : s.Nonempty) :
    star K s = ∅ ∨ ContractibleSpace (star K s) := by
  by_cases h : (star K s).Nonempty
  · exact Or.inr (star_contractible K ((star_nonempty_iff K hs).mp h))
  · exact Or.inl (not_nonempty_iff_eq_empty.mp h)

theorem iUnion_vertexStar : (⋃ v : Vertex K,vertexStar K v) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨s,hs,hxs⟩ := x.property
  have hp : ∃ i ∈ s,0 < x.val i := by
    by_contra hn
    push Not at hn
    have hz : ∑ i ∈ s,x.val i=0 :=
      Finset.sum_eq_zero (fun i hi ↦ le_antisymm (hn i hi) (hxs.1 i))
    linarith [hxs.2.2]
  obtain ⟨i,hi,hp⟩ := hp
  have hv : ({i} : Finset ι) ∈ K.faces :=
    (K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i)
  refine mem_iUnion.mpr ⟨⟨i,hv⟩,?_⟩
  simpa only [vertexStar,star,mem_ofPred_eq,Finset.mem_singleton,forall_eq] using hp

theorem vertexStar_contractible (v : Vertex K) : ContractibleSpace (vertexStar K v) :=
  star_contractible K v.property

theorem vertexStar_intersection (s : Finset (Vertex K)) :
    (⋂ v ∈ s,vertexStar K v) = star K (s.image Subtype.val) := by
  ext x
  simp only [mem_iInter]
  constructor
  · intro h i hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    exact h v hv _ (Finset.mem_singleton_self _)
  · intro h v hv i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact h v.val (Finset.mem_image.mpr ⟨v,hv,rfl⟩)

theorem vertexStar_intersection_nonempty_iff (s : Finset (Vertex K)) (hs : s.Nonempty) :
    (⋂ v ∈ s,vertexStar K v).Nonempty ↔ s.image Subtype.val ∈ K.faces := by
  rw [vertexStar_intersection]
  exact star_nonempty_iff K (hs.image _)

theorem vertexStar_intersection_empty_or_contractible (s : Finset (Vertex K)) (hs : s.Nonempty) :
    (⋂ v ∈ s,vertexStar K v) = ∅ ∨ ContractibleSpace ↥(⋂ v ∈ s,vertexStar K v) := by
  rw [vertexStar_intersection]
  exact star_empty_or_contractible K (hs.image _)

def closedFaceIn (s : K.faces) : Set (realization K) := {x | x.val ∈ closedFace s.val}

/-- A neighborhood meeting finitely many closed faces meets only finitely many vertex stars. -/
theorem locallyFinite_vertexStar (hK : LocallyFinite (closedFaceIn K)) :
    LocallyFinite (vertexStar K) := by
  intro x
  obtain ⟨U,hU,hfin⟩ := hK x
  let A : Set K.faces := {s | (closedFaceIn K s ∩ U).Nonempty}
  have hA : A.Finite := hfin
  have hv : (⋃ s ∈ A,(s.val : Set ι)).Finite :=
    hA.biUnion (fun s _ ↦ s.val.finite_toSet)
  have hpre : {v : Vertex K | v.val ∈ ⋃ s ∈ A,(s.val : Set ι)}.Finite :=
    hv.preimage Subtype.val_injective.injOn
  refine ⟨U,hU,hpre.subset ?_⟩
  intro v hvU
  obtain ⟨y,hy,hyU⟩ := hvU
  obtain ⟨s,hs,hys⟩ := y.property
  have hvpos : 0 < y.val v.val := by simpa [vertexStar,star] using hy
  have hvs : v.val ∈ s := by
    by_contra hn
    exact (ne_of_gt hvpos) (hys.2.1 v.val hn)
  exact mem_iUnion.mpr ⟨⟨s,hs⟩,mem_iUnion.mpr ⟨⟨y,hys,hyU⟩,hvs⟩⟩

/-- In particular all finite complexes satisfy the local-finiteness hypothesis. -/
theorem locallyFinite_closedFaceIn [Finite K.faces] : LocallyFinite (closedFaceIn K) :=
  locallyFinite_of_finite _

end ANNS.SimplicialStars
