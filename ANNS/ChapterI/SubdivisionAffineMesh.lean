module

public import ANNS.ChapterI.SubdivisionAffineEvaluation

/-! # Vertex mesh bounds control the full continuous affine simplex

Convex combinations remain in the convex hull of the vertices. Therefore
the vertex diameter bound controls every pair of points of the actual
continuous simplex, as required by the Lebesgue smallness criterion.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Convexity
open scoped Simplicial BigOperators Classical

namespace ANNS.SubdivisionUniversal

open SimplicialChains SmallSingular
universe u

theorem affine_coordinates {n k : ℕ} (v : Fin (k+1) → Vertex.{u} n) (x : Vertex.{u} k) :
    coordinates n (affine v x)=∑ i,x.down.weights i • coordinates n (v i) := by
  funext j
  change (x.down.iConvexComb (fun i ↦ (v i).down)).weights j=_
  rw [SubdivisionAffine.combination_weights]
  simp only [Finset.sum_apply,Pi.smul_apply,coordinates,smul_eq_mul]

theorem affine_coordinates_mem {n k : ℕ} (v : Fin (k+1) → Vertex.{u} n) (x : Vertex.{u} k) :
    coordinates n (affine v x) ∈ _root_.convexHull ℝ (Set.range (coordinates n ∘ v)) := by
  rw [affine_coordinates]
  apply (convex_convexHull ℝ _).sum_mem (fun i _ ↦ x.down.weights_nonneg i)
    x.down.total_of_fintype
  intro i _
  exact subset_convexHull ℝ _ ⟨i,rfl⟩

theorem affine_dist_le {n k : ℕ} (v : Fin (k+1) → Vertex.{u} n) (D : ℝ)
    (hv : ∀ i j,dist (coordinates n (v i)) (coordinates n (v j)) ≤ D)
    (x y : Vertex.{u} k) : dist (coordinates n (affine v x)) (coordinates n (affine v y)) ≤ D :=
  SubdivisionGeometry.convexHull_dist_le k (coordinates n ∘ v) D hv
    (affine_coordinates_mem v x) (affine_coordinates_mem v y)

theorem coordinates_dist_le_one (n : ℕ) (x y : Vertex.{u} n) :
    dist (coordinates n x) (coordinates n y) ≤ 1 :=
  (Metric.dist_le_diam_of_mem (StdSimplex.isBounded_range_toFun_comp_weights (Fin (n+1)))
    ⟨x.down,rfl⟩ ⟨y.down,rfl⟩).trans
      (StdSimplex.diam_range_toFun_comp_weights_subset_closedBall (Fin (n+1)))

theorem universal_mesh (n : ℕ) :
    universal.{u} n ∈ SubdivisionGeometry.meshSupport (coordinates n) n 1 :=
  generator_supported (VertexTuples.simplicial (Vertex.{u} n)) n _
    (fun i j ↦ coordinates_dist_le_one n (vertices n i) (vertices n j))

def affineContinuous {n k : ℕ} (v : Fin (k+1) → Vertex.{u} n) :
    SimplexCategory.toTop.{u}.obj ⦋k⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
  TopCat.ofHom ⟨affine v,continuous_uliftUp.comp
    ((SubdivisionAffine.continuous_combination (fun i ↦ (v i).down)).comp continuous_uliftDown)⟩

variable (X : Type u) [TopologicalSpace X]

theorem evaluation_precompose {n k : ℕ} (s : (singular X) _⦋n⦌) (v : Fin (k+1) → Vertex.{u} n) :
    (evaluation X s).app (Opposite.op ⦋k⦌) v=precomposeSimplex X s (affineContinuous v) := rfl

theorem evaluation_mesh_small {κ : Type*} (U : κ → Set X)
    (hU : ∀ i,IsOpen (U i)) (hcover : ∀ x,∃ i,x ∈ U i)
    {n : ℕ} (s : (singular X) _⦋n⦌) :
    ∃ ε > 0,∀ k D,D < ε → ∀ v : Fin (k+1) → Vertex.{u} n,
      (∀ i j,dist (coordinates n (v i)) (coordinates n (v j)) ≤ D) →
        (evaluation X s).app (Opposite.op ⦋k⦌) v ∈ (cover X U).obj _ := by
  obtain ⟨ε,hε,H⟩ := exists_mesh_small X U hU hcover s
  refine ⟨ε,hε,fun k D hD v hv ↦ ?_⟩
  rw [evaluation_precompose]
  apply H k (affineContinuous v)
  intro a b
  exact (affine_dist_le v D hv a b).trans_lt hD

end ANNS.SubdivisionUniversal
