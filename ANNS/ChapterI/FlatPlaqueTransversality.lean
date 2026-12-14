module

public import ANNS.ChapterI.FixedHorizontalLeaf
public import ANNS.ChapterI.SubmersionHolonomy

/-! # I.8.68. The horizontal differential and the vertical kernel are complementary -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle

open Bundle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [MulAction G F] (c : Cocycle ι X G)
variable [TopologicalSpace F] [ContinuousSMul G F]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H F]
    [IsManifold 𝓘(ℝ,H) ∞ F] (hc : c.IsFlat) (ha : ∀ g : G, ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ (fun v : F ↦ g • v))

attribute [local instance] flatProductCharted flatProductSmooth
local notation "𝒜" => c.smoothPresentation E hc ha

open SmoothSlices

theorem split_tangent {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℝ A] [Module ℝ B]
    (s : A →ₗ[ℝ] B) (p : B →ₗ[ℝ] A) (h : LeftInverse p s) : IsCompl s.range p.ker := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro z ⟨x,rfl⟩ hx
    have he := (h x).symm.trans (LinearMap.mem_ker.mp hx)
    rw [he,map_zero]
  · rw [codisjoint_iff,eq_top_iff]
    intro z _
    exact Submodule.mem_sup.mpr ⟨s (p z),⟨_,rfl⟩,z-s (p z),LinearMap.mem_ker.mpr
      (by rw [map_sub,h (p z),sub_self]),add_sub_cancel _ _⟩

variable (E)

theorem transversal (i : ι) (v : F) (x : X) (hx : x ∈ c.U i) :
    letI := (𝒜).chartedSpace
    IsCompl (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E × H) (c.localGraph i v) x).range
      (mfderiv 𝓘(ℝ,E × H) 𝓘(ℝ,E) c.projection (c.localGraph i v x)).ker := by
  let := (𝒜).chartedSpace
  let := (𝒜).isManifold
  have hd := mfderiv_comp x ((c.smooth_projection E hc ha).mdifferentiable (by simp) _)
    (((c.localGraph_smooth E hc ha i v).contMDiffAt ((c.isOpen_U i).mem_nhds hx)).mdifferentiableAt
      (by simp))
  have hid : c.projection ∘ c.localGraph i v=id := rfl
  rw [hid,mfderiv_id] at hd
  apply split_tangent
  intro z
  exact (congrArg (fun L ↦ L z) hd).symm

theorem vertical_submersion [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] :
    letI := (𝒜).chartedSpace
    Manifold.IsSubmersion 𝓘(ℝ,E × H) 𝓘(ℝ,E) ∞ (c.projection (F := F)) := by
  let := (𝒜).chartedSpace
  let := (𝒜).isManifold
  exact (submersion (c.smooth_projection E hc ha) (c.projection_regular E hc ha)).isSubmersion

end ANNS.CousinData.Cocycle
