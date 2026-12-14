module

public import ANNS.ChapterI.TriangleBoundaryAlgebra
public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Mathlib.Analysis.Convex.StdSimplex

/-! # The three-edge geometric complex of ANNS I.7.19(i)

The vertices are the three standard basis vectors in R^3. The abstract faces
are exactly the nonempty proper subsets of those three vertices. Transporting
them along this affine independent family gives an actual geometric simplicial
complex with the common-face intersection property.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Geometry
open scoped Classical

namespace ANNS.TriangleBoundary

abbrev Ambient := Fin 3 → ℝ

def vertex (i : Fin 3) : Ambient := Pi.single i 1

theorem vertex_injective : Injective vertex := by
  intro i j he
  apply (Pi.basisFun ℝ (Fin 3)).injective
  simpa only [Pi.basisFun_apply,vertex] using he

def abstractComplex : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s.card ≤ 2}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1,fun t hts ht ↦ ⟨ht,?_⟩⟩
    exact (Finset.card_le_card hts).trans hs.2

theorem abstract_faces (s : Finset (Fin 3)) :
    s ∈ abstractComplex.faces ↔ s.Nonempty ∧ s.card ≤ 2 := Iff.rfl

theorem vertex_face (i : Fin 3) : {i} ∈ abstractComplex.faces := by
  simp [abstractComplex]

theorem edge_face (i : Fin 3) : {i,i+1} ∈ abstractComplex.faces := by
  fin_cases i <;> norm_num [abstractComplex]

theorem no_higher_faces (s : Finset (Fin 3)) (hs : s ∈ abstractComplex.faces) : s.card ≤ 2 := hs.2

/-- The geometric complex, on the exact R^3 vertices from the exercise. -/
def geometricComplex : SimplicialComplex ℝ Ambient :=
  SimplicialComplex.ofAffineIndependent (abstractComplex.map vertex) (by
    apply (Pi.basisFun ℝ (Fin 3)).linearIndependent.affineIndependent.range.mono
    intro x hx
    simp only [mem_iUnion,Finset.mem_coe] at hx
    obtain ⟨_,⟨s,_,rfl⟩,hx⟩ := hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i,by simp only [Pi.basisFun_apply,vertex]⟩)

theorem geometric_face_iff (s : Finset Ambient) :
    s ∈ geometricComplex.faces ↔ ∃ t, t ∈ abstractComplex.faces ∧ t.image vertex = s := Iff.rfl

theorem geometric_edge_face (i : Fin 3) : {vertex i,vertex (i+1)} ∈ geometricComplex.faces := by
  apply (geometric_face_iff _).mpr
  exact ⟨{i,i+1},edge_face i,by simp⟩

/-- Intersections of closed faces are precisely their common faces. -/
theorem common_face (s t : Finset Ambient) (hs : s ∈ geometricComplex.faces)
    (ht : t ∈ geometricComplex.faces) :
    convexHull ℝ (s : Set Ambient) ∩ convexHull ℝ (t : Set Ambient) =
      convexHull ℝ ((s : Set Ambient) ∩ (t : Set Ambient)) :=
  geometricComplex.convexHull_inter_convexHull hs ht

def closedTriangle : Set Ambient := {x | (∀ i,0 ≤ x i) ∧ ∑ i,x i=1}

/-- Conv° for this simplex: all barycentric coordinates are strictly positive. -/
def openTriangle : Set Ambient := {x | (∀ i,0 < x i) ∧ ∑ i,x i=1}

def geometricBoundary : Set Ambient := closedTriangle \ openTriangle

theorem convex_closedTriangle : Convex ℝ closedTriangle := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
  simp_rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,hx.2,hy.2,mul_one,hab]

theorem vertex_mem_closedTriangle (i : Fin 3) : vertex i ∈ closedTriangle := by
  constructor
  · intro j
    simp only [vertex,Pi.single_apply]
    split_ifs <;> norm_num
  · simp [vertex]

theorem convexHull_vertices : convexHull ℝ (range vertex) = closedTriangle := by
  apply le_antisymm
  · exact convexHull_min (by rintro _ ⟨i,rfl⟩; exact vertex_mem_closedTriangle i) convex_closedTriangle
  · intro x hx
    have he : Finset.univ.centerMass x vertex = x := by
      rw [Finset.univ.centerMass_eq_of_sum_1 _ hx.2]
      ext i
      simp [vertex,Pi.single_apply]
    rw [← he]
    exact Finset.univ.centerMass_mem_convexHull (fun i _ ↦ hx.1 i)
      (hx.2.symm ▸ zero_lt_one) (fun i _ ↦ mem_range_self i)

theorem mem_geometricBoundary (x : Ambient) :
    x ∈ geometricBoundary ↔ x ∈ closedTriangle ∧ ∃ i,x i=0 := by
  constructor
  · rintro ⟨hx,hnot⟩
    refine ⟨hx,?_⟩
    by_contra hn
    push Not at hn
    apply hnot
    exact ⟨fun i ↦ lt_of_le_of_ne (hx.1 i) (Ne.symm (hn i)),hx.2⟩
  · rintro ⟨hx,i,hi⟩
    exact ⟨hx,fun h ↦ (ne_of_gt (h.1 i)) hi⟩

end ANNS.TriangleBoundary
