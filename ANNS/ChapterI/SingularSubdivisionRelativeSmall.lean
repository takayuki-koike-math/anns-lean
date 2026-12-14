module

public import ANNS.ChapterI.SingularSubdivisionSmall

/-! # Relative Lebesgue smallness and subdivision

Only the image of the simplex must be covered. The open family need not
cover the ambient space. This is the form needed for arbitrary chart domains.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Set Filter Topology Convexity
open scoped Simplicial Topology Classical

namespace ANNS.SmallSingular

universe u v
local instance relativeSimplexMetric (n : ℕ) : MetricSpace (SimplexCategory.toTop.{u}.obj ⦋n⦌) :=
  (simplexCoordinates_embedding n).comapMetricSpace (simplexCoordinates n)

local instance relativeSimplexCompact (n : ℕ) : CompactSpace (SimplexCategory.toTop.{u}.obj ⦋n⦌) := by
  change CompactSpace (ULift.{u} (StdSimplex ℝ (Fin (n+1))))
  infer_instance

variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    (hU : ∀ i,IsOpen (U i))

include hU in
theorem simplex_lebesgue_relative {n : ℕ} (s : (singular X) _⦋n⦌)
    (hs : ∀ x,∃ i,s.down.hom x ∈ U i) :
    ∃ ε > 0,∀ a : SimplexCategory.toTop.{u}.obj ⦋n⦌,∃ i,∀ b,
      dist (simplexCoordinates n b) (simplexCoordinates n a)<ε → s.down.hom b ∈ U i := by
  have hc : (univ : Set (SimplexCategory.toTop.{u}.obj ⦋n⦌)) ⊆ ⋃ i,s.down.hom ⁻¹' U i := by
    intro a _
    exact mem_iUnion.mpr (hs a)
  obtain ⟨ε,hε,H⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i ↦ (hU i).preimage s.down.hom.continuous) hc
  refine ⟨ε,hε,fun a ↦ ?_⟩
  obtain ⟨i,hi⟩ := H a (mem_univ a)
  exact ⟨i,fun b hb ↦ hi hb⟩

include hU in
theorem exists_mesh_small_relative {n : ℕ} (s : (singular X) _⦋n⦌)
    (hs : ∀ x,∃ i,s.down.hom x ∈ U i) :
    ∃ ε > 0,∀ m (τ : SimplexCategory.toTop.{u}.obj ⦋m⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌),
      (∀ a b,dist (simplexCoordinates n (τ.hom a)) (simplexCoordinates n (τ.hom b))<ε) →
        precomposeSimplex X s τ ∈ (cover X U).obj _ := by
  obtain ⟨ε,hε,H⟩ := simplex_lebesgue_relative X U hU s hs
  refine ⟨ε,hε,fun m τ hτ ↦ ?_⟩
  let a : SimplexCategory.toTop.{u}.obj ⦋m⦌ := Classical.choice inferInstance
  obtain ⟨i,hi⟩ := H (τ.hom a)
  exact (mem_cover_iff X U _ _).mpr ⟨i,fun b ↦ hi (τ.hom b) (hτ b a)⟩

end ANNS.SmallSingular

namespace ANNS.SubdivisionUniversal
open SmallSingular
universe u v
variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    (hU : ∀ i,IsOpen (U i))

include hU in
theorem evaluation_mesh_small_relative {n : ℕ} (s : (singular X) _⦋n⦌)
    (hs : ∀ x,∃ i,s.down.hom x ∈ U i) :
    ∃ ε > 0,∀ k D,D < ε → ∀ v : Fin (k+1) → Vertex.{u} n,
      (∀ i j,dist (coordinates n (v i)) (coordinates n (v j)) ≤ D) →
        (evaluation X s).app (Opposite.op ⦋k⦌) v ∈ (cover X U).obj _ := by
  obtain ⟨ε,hε,H⟩ := exists_mesh_small_relative X U hU s hs
  refine ⟨ε,hε,fun k D hD v hv ↦ ?_⟩
  rw [evaluation_precompose]
  exact H k (affineContinuous v) (fun a b ↦ (affine_dist_le v D hv a b).trans_lt hD)

end ANNS.SubdivisionUniversal

namespace ANNS.SingularSubdivision
open SimplicialChains SimplicialCochains SmallSingular SubdivisionUniversal SubdivisionGeometry
universe u v
variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    (hU : ∀ i,IsOpen (U i))

include hU in
theorem eventually_small_generator_relative (n : ℕ) (s : (singular X) _⦋n⦌)
    (hs : ∀ x,∃ i,s.down.hom x ∈ U i) :
    ∃ N,((subdivision X n)^N) (generator (singular X) s) ∈
      SubcomplexChains.chains (cover X U) n := by
  obtain ⟨ε,hε,H⟩ := evaluation_mesh_small_relative X U hU s hs
  have ht : Tendsto (fun N : ℕ ↦ (ratio n)^N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg n) (ratio_lt_one n)
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨N,?_⟩
  rw [subdivision_pow_generator]
  have hm : ((VertexTuples.subdivision (Vertex.{u} n) (center n) n)^N) (universal n) ∈
      meshSupport (coordinates n) n ((ratio n)^N) := by
    simpa only [mul_one] using subdivision_pow_mesh (coordinates n) (center n)
      (center_coordinates n) n N 1 (universal_mesh n)
  apply map_supported (VertexTuples.simplicial (Vertex.{u} n)) n _
    (SubcomplexChains.chains (cover X U) n) (pushforward (evaluation X s) n) _ hm
  intro t ht
  rw [pushforward_generator]
  exact generator_subcomplex (singular X) n (cover X U) (H n ((ratio n)^N) hN t ht)

end ANNS.SingularSubdivision
