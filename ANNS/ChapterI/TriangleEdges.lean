module

public import ANNS.ChapterI.TriangleGeometry
public import ANNS.ChapterI.SingularPaths

/-! # The affine edges and the underlying triangle boundary in I.7.19

ANNS defines Conv° by strictly positive barycentric coefficients. This agrees
with openTriangle below. The three affine interval charts give exactly its
complement in the closed triangle and the underlying geometric complex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Geometry Topology
open scoped Classical

namespace ANNS.TriangleBoundary

theorem barycentric_sum (x : Ambient) : ∑ i,x i • vertex i = x := by
  ext i
  simp [vertex,Pi.single_apply]

theorem openTriangle_barycentric (x : Ambient) :
    x ∈ openTriangle ↔ ∃ w : Ambient, (∀ i,0 < w i) ∧ ∑ i,w i=1 ∧ ∑ i,w i • vertex i=x := by
  constructor
  · intro hx
    exact ⟨x,hx.1,hx.2,barycentric_sum x⟩
  · rintro ⟨w,hw,hs,he⟩
    rw [barycentric_sum] at he
    subst x
    exact ⟨hw,hs⟩

def edgePoint (i : Fin 3) (t : ℝ) : Ambient := (1-t) • vertex i + t • vertex (i+1)

@[simp] theorem edgePoint_zero (i : Fin 3) : edgePoint i 0 = vertex i := by simp [edgePoint]
@[simp] theorem edgePoint_one (i : Fin 3) : edgePoint i 1 = vertex (i+1) := by simp [edgePoint]

theorem continuous_edgePoint (i : Fin 3) : Continuous (edgePoint i) := by unfold edgePoint; fun_prop

theorem edgePoint_next (i : Fin 3) (t : ℝ) : edgePoint i t (i+1) = t := by
  fin_cases i <;> simp [edgePoint,vertex]

theorem edgePoint_injective (i : Fin 3) : Injective (edgePoint i) := by
  intro t s he
  simpa only [edgePoint_next] using congrArg (fun x : Ambient ↦ x (i+1)) he

theorem edgePoint_mem_boundary (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 1) :
    edgePoint i t ∈ geometricBoundary := by
  rw [mem_geometricBoundary]
  refine ⟨?_,⟨i+2,?_⟩⟩
  · exact convex_closedTriangle (vertex_mem_closedTriangle i) (vertex_mem_closedTriangle (i+1))
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
  · fin_cases i <;> simp [edgePoint,vertex]

theorem boundary_covered (x : Ambient) (hx : x ∈ geometricBoundary) :
    ∃ i : Fin 3, ∃ t ∈ Icc (0 : ℝ) 1, edgePoint i t=x := by
  obtain ⟨hc,i,hi⟩ := (mem_geometricBoundary x).mp hx
  have hs : x 0+x 1+x 2=1 := by simpa only [Fin.sum_univ_three] using hc.2
  have h0 := hc.1 0
  have h1 := hc.1 1
  have h2 := hc.1 2
  fin_cases i
  · change x 0=0 at hi
    refine ⟨1,x 2,⟨h2,by linarith⟩,?_⟩
    ext j
    fin_cases j <;> simp [edgePoint,vertex] <;> linarith
  · change x 1=0 at hi
    refine ⟨2,x 0,⟨h0,by linarith⟩,?_⟩
    ext j
    fin_cases j <;> simp [edgePoint,vertex] <;> linarith
  · change x 2=0 at hi
    refine ⟨0,x 1,⟨h1,by linarith⟩,?_⟩
    ext j
    fin_cases j <;> simp [edgePoint,vertex] <;> linarith

theorem edgePoint_image (i : Fin 3) :
    edgePoint i '' Icc (0 : ℝ) 1 = convexHull ℝ ({vertex i,vertex (i+1)} : Set Ambient) := by
  rw [convexHull_pair,segment_eq_image_lineMap]
  congr 1
  funext t
  exact (AffineMap.lineMap_apply_module _ _ t).symm

theorem abstract_face_subset_edge (s : Finset (Fin 3)) (hs : s ∈ abstractComplex.faces) :
    ∃ i : Fin 3, s ⊆ {i,i+1} := by
  have h : ∀ s : Finset (Fin 3), s.Nonempty ∧ s.card ≤ 2 → ∃ i : Fin 3,s ⊆ {i,i+1} := by decide
  exact h s hs

theorem geometricComplex_space : geometricComplex.space = geometricBoundary := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨t,ht,rfl⟩ := (geometric_face_iff s).mp hs
    obtain ⟨i,hi⟩ := abstract_face_subset_edge t ht
    have hsub : (t.image vertex : Set Ambient) ⊆ {vertex i,vertex (i+1)} := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp (hi hj) with he | he
      · exact Or.inl (congrArg vertex he)
      · exact Or.inr (congrArg vertex (Finset.mem_singleton.mp he))
    have he := convexHull_mono hsub hx
    rw [← edgePoint_image] at he
    obtain ⟨r,hr,rfl⟩ := he
    exact edgePoint_mem_boundary i hr
  · intro hx
    obtain ⟨i,t,ht,rfl⟩ := boundary_covered x hx
    apply geometricComplex.convexHull_subset_space (geometric_edge_face i)
    have he : edgePoint i t ∈ edgePoint i '' Icc (0 : ℝ) 1 := ⟨t,ht,rfl⟩
    simpa only [edgePoint_image,Finset.coe_insert,Finset.coe_singleton] using he

/-- The closed-edge characteristic map is a homeomorphism, with the required affine formula. -/
def edgeChart (i : Fin 3) : unitInterval ≃ₜ convexHull ℝ ({vertex i,vertex (i+1)} : Set Ambient) :=
  (((continuous_edgePoint i).comp continuous_subtypeVal).isClosedEmbedding
    ((edgePoint_injective i).comp Subtype.val_injective)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by
        rw [range_comp,Subtype.range_coe_subtype]
        exact edgePoint_image i))

end ANNS.TriangleBoundary
