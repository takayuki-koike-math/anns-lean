module

import ANNS.ChapterI.TriangulatedGoodCover

/-! A triangulation is explicit geometric data; its existence is not inferred. -/

noncomputable section
open Set
open ANNS.SimplicialStars

variable {X ι : Type*} [TopologicalSpace X] (T : Triangulation X ι)

example : LocallyFinite T.openStar := T.locallyFinite_openStar

example (v : T.Vertex) : IsOpen (T.openStar v) := T.isOpen_openStar v

example : (⋃ v,T.openStar v)=univ := T.iUnion_openStar

example (s : Finset T.Vertex) (hs : s.Nonempty)
    (hne : (⋂ v ∈ s,T.openStar v).Nonempty) :
    ContractibleSpace ↥(⋂ v ∈ s,T.openStar v) := T.intersection_contractible s hs hne

example [CompactSpace X] : Finite T.Vertex := T.finite_vertices

example [CompactSpace X] : Finite T.complex.faces := T.finite_faces
