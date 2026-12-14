module

public import ANNS.ChapterI.SmallSingularSubcomplex
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Basic

/-! # Lebesgue smallness for the actual topological singular simplex

The metric is pulled back from the barycentric-coordinate sup metric,
with the existing topology retained. Compactness and the Lebesgue number
lemma are supplied by mathlib. Consequently shrinking coordinate mesh
is enough for every resulting singular simplex to lie in one cover set.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Set Filter Topology Convexity
open scoped Simplicial Topology

namespace ANNS.SmallSingular

universe u v w

def simplexCoordinates (n : ℕ) (x : SimplexCategory.toTop.{u}.obj ⦋n⦌) : Fin (n+1) → ℝ :=
  x.down.weights

theorem simplexCoordinates_embedding (n : ℕ) : Topology.IsEmbedding (simplexCoordinates.{u} n) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).comp Topology.IsEmbedding.uliftDown

local instance simplexMetric (n : ℕ) : MetricSpace (SimplexCategory.toTop.{u}.obj ⦋n⦌) :=
  (simplexCoordinates_embedding n).comapMetricSpace (simplexCoordinates n)

local instance simplexCompact (n : ℕ) : CompactSpace (SimplexCategory.toTop.{u}.obj ⦋n⦌) := by
  change CompactSpace (ULift.{u} (StdSimplex ℝ (Fin (n+1))))
  infer_instance

variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    (hU : ∀ i,IsOpen (U i)) (hcover : ∀ x,∃ i,x ∈ U i)

include hU hcover in
theorem simplex_lebesgue {n : ℕ} (s : (singular X) _⦋n⦌) :
    ∃ ε > 0,∀ a : SimplexCategory.toTop.{u}.obj ⦋n⦌,∃ i,∀ b,
      dist (simplexCoordinates n b) (simplexCoordinates n a)<ε → s.down.hom b ∈ U i := by
  have hc : (univ : Set (SimplexCategory.toTop.{u}.obj ⦋n⦌)) ⊆
      ⋃ i,s.down.hom ⁻¹' U i := by
    intro a _
    obtain ⟨i,hi⟩ := hcover (s.down.hom a)
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨ε,hε,H⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i ↦ (hU i).preimage s.down.hom.continuous) hc
  refine ⟨ε,hε,fun a ↦ ?_⟩
  obtain ⟨i,hi⟩ := H a (mem_univ a)
  exact ⟨i,fun b hb ↦ hi hb⟩

def precomposeSimplex {n m : ℕ} (s : (singular X) _⦋n⦌)
    (τ : SimplexCategory.toTop.{u}.obj ⦋m⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    (singular X) _⦋m⦌ := ULift.up (τ ≫ s.down)

include hU hcover in
theorem exists_mesh_small {n : ℕ} (s : (singular X) _⦋n⦌) :
    ∃ ε > 0,∀ m (τ : SimplexCategory.toTop.{u}.obj ⦋m⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌),
      (∀ a b,dist (simplexCoordinates n (τ.hom a)) (simplexCoordinates n (τ.hom b))<ε) →
        precomposeSimplex X s τ ∈ (cover X U).obj _ := by
  obtain ⟨ε,hε,H⟩ := simplex_lebesgue X U hU hcover s
  refine ⟨ε,hε,fun m τ hτ ↦ ?_⟩
  let a : SimplexCategory.toTop.{u}.obj ⦋m⦌ := Classical.choice inferInstance
  obtain ⟨i,hi⟩ := H (τ.hom a)
  apply (mem_cover_iff X U _ _).mpr
  exact ⟨i,fun b ↦ hi (τ.hom b) (hτ b a)⟩

include hU hcover in
theorem eventually_small_of_mesh {n : ℕ} (s : (singular X) _⦋n⦌)
    {J : Type w} (τ : ℕ → J → (SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌))
    (mesh : ℕ → ℝ) (hmesh : Tendsto mesh atTop (𝓝 0))
    (hτ : ∀ N j a b,
      dist (simplexCoordinates n ((τ N j).hom a)) (simplexCoordinates n ((τ N j).hom b)) ≤ mesh N) :
    ∃ N,∀ j,precomposeSimplex X s (τ N j) ∈ (cover X U).obj _ := by
  obtain ⟨ε,hε,H⟩ := exists_mesh_small X U hU hcover s
  obtain ⟨N,hN⟩ := (hmesh.eventually (gt_mem_nhds hε)).exists
  exact ⟨N,fun j ↦ H n (τ N j) (fun a b ↦ (hτ N j a b).trans_lt hN)⟩

end ANNS.SmallSingular
