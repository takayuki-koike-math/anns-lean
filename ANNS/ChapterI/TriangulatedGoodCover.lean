module

public import ANNS.ChapterI.SimplicialGoodCover
public import Mathlib.Topology.Compactness.LocallyFinite

/-! # Transporting a locally finite triangulation to its underlying space

The input consists only of a simplicial complex, its actual barycentric
realization, a homeomorphism and local finiteness of the closed simplices.
Openness, contractibility of finite intersections, and finiteness in the
compact case are conclusions. Existence of a triangulation of an arbitrary
smooth manifold is not proved or installed as a global instance here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped Classical

namespace ANNS.SimplicialStars

universe u

variable {X ι : Type*} [TopologicalSpace X]

/-- The topological part of the triangulation used after ANNS I.8.10, p.124. -/
structure Triangulation (X : Type*) [TopologicalSpace X] (ι : Type*) where
  complex : PreAbstractSimplicialComplex ι
  homeomorph : X ≃ₜ realization complex
  locallyFinite : LocallyFinite (closedFaceIn complex)

namespace Triangulation

variable (T : Triangulation X ι)

abbrev Vertex := SimplicialStars.Vertex T.complex

def openStar (v : T.Vertex) : Set X := T.homeomorph ⁻¹' vertexStar T.complex v

theorem isOpen_openStar (v : T.Vertex) : IsOpen (T.openStar v) :=
  (isOpen_star T.complex {v.val}).preimage T.homeomorph.continuous

theorem openStar_nonempty (v : T.Vertex) : (T.openStar v).Nonempty := by
  obtain ⟨x,hx⟩ := (star_nonempty_iff T.complex (Finset.singleton_nonempty v.val)).mpr v.property
  exact ⟨T.homeomorph.symm x,by simpa [openStar,vertexStar] using hx⟩

theorem iUnion_openStar : (⋃ v,T.openStar v)=univ := by
  simp only [openStar,← preimage_iUnion,iUnion_vertexStar,preimage_univ]

theorem locallyFinite_openStar : LocallyFinite T.openStar :=
  (locallyFinite_vertexStar T.complex T.locallyFinite).preimage_continuous T.homeomorph.continuous

/-- A homeomorphism of the actual finite intersection, not merely its homotopy type. -/
def intersectionHomeomorph (s : Finset T.Vertex) :
    (⋂ v ∈ s,T.openStar v) ≃ₜ star T.complex (s.image Subtype.val) :=
  T.homeomorph.subtype (fun x ↦ by
    rw [← vertexStar_intersection]
    simp only [mem_iInter,openStar,mem_preimage])

theorem intersection_nonempty_iff (s : Finset T.Vertex) (hs : s.Nonempty) :
    (⋂ v ∈ s,T.openStar v).Nonempty ↔ s.image Subtype.val ∈ T.complex.faces := by
  rw [← star_nonempty_iff T.complex (hs.image Subtype.val)]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨T.intersectionHomeomorph s ⟨x,hx⟩,(T.intersectionHomeomorph s ⟨x,hx⟩).property⟩
  · rintro ⟨x,hx⟩
    exact ⟨(T.intersectionHomeomorph s).symm ⟨x,hx⟩,
      ((T.intersectionHomeomorph s).symm ⟨x,hx⟩).property⟩

theorem intersection_contractible (s : Finset T.Vertex) (hs : s.Nonempty)
    (hne : (⋂ v ∈ s,T.openStar v).Nonempty) :
    ContractibleSpace ↥(⋂ v ∈ s,T.openStar v) := by
  let := star_contractible T.complex ((T.intersection_nonempty_iff s hs).mp hne)
  exact (T.intersectionHomeomorph s).contractibleSpace

theorem finite_stars_meeting_compact {S : Set X} (hS : IsCompact S) :
    {v : T.Vertex | (T.openStar v ∩ S).Nonempty}.Finite :=
  T.locallyFinite_openStar.finite_nonempty_inter_compact hS

/-- Compactness makes the entire vertex set finite; a finite subcover is not assumed. -/
theorem finite_vertices [CompactSpace X] : Finite T.Vertex := by
  let := T.locallyFinite_openStar.fintypeOfCompact T.openStar_nonempty
  infer_instance

/-- Every simplex is finite in number as well, including the possible empty face. -/
theorem finite_faces [CompactSpace X] : Finite T.complex.faces := by
  let := T.homeomorph.compactSpace
  have hfin := T.locallyFinite.finite_nonempty_of_compact
  have hzero : ({s : T.complex.faces | s.val=∅} : Set T.complex.faces).Subsingleton := by
    intro a ha b hb
    exact Subtype.ext (ha.trans hb.symm)
  have hcover : (univ : Set T.complex.faces) ⊆
      {s | (closedFaceIn T.complex s).Nonempty} ∪ {s | s.val=∅} := by
    intro s _
    rcases s.val.eq_empty_or_nonempty with hs | hs
    · exact Or.inr hs
    · exact Or.inl ⟨⟨barycenter s.val,⟨s.val,s.property,barycenter_mem s.val hs⟩⟩,barycenter_mem s.val hs⟩
  let := ((hfin.union hzero.finite).subset hcover).fintype
  exact Finite.of_surjective (fun s : (univ : Set T.complex.faces) ↦ s.val)
    (fun s ↦ ⟨⟨s,mem_univ s⟩,rfl⟩)

end Triangulation

/-- The existence-only topological contract. There is no theorem asserting this
for arbitrary smooth manifolds in the present library. -/
def Triangulable (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ ι : Type u,Nonempty (Triangulation X ι)

/-- The open-star consequence of an explicitly supplied existence input. -/
theorem goodCover_of_triangulable {X : Type u} [TopologicalSpace X] (h : Triangulable X) :
    ∃ (ι : Type u) (U : ι → Set X),(∀ i,IsOpen (U i)) ∧ LocallyFinite U ∧
      (⋃ i,U i)=univ ∧ ∀ s : Finset ι,s.Nonempty → (⋂ i ∈ s,U i).Nonempty →
        ContractibleSpace ↥(⋂ i ∈ s,U i) := by
  obtain ⟨ι,⟨T⟩⟩ := h
  exact ⟨T.Vertex,T.openStar,T.isOpen_openStar,T.locallyFinite_openStar,T.iUnion_openStar,
    T.intersection_contractible⟩

end ANNS.SimplicialStars
