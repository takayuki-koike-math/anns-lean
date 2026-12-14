module

public import ANNS.ChapterI.ImmersedHorizontalLeaves

/-! # I.8.68. Embedded horizontal graphs and their diffeomorphisms onto base domains -/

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

open SmoothModels

variable (E)

theorem horizontal_graph {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    {S : Set (c.TotalSpace (F := F))} (e : Y ≃ₜ S) (p : Y → X)
    (hp : IsLocalHomeomorph p) (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p)
    (hg : ∀ y,∃ i v,∀ᶠ z in 𝓝 y,
      c.projection (e z).val ∈ c.U i ∧ c.flatChart i (e z).val=(p z,v)) :
    letI := (𝒜).chartedSpace
    ∃ (_ : ChartedSpace E S), IsManifold 𝓘(ℝ,E) ∞ S ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,E × H) ∞ (Subtype.val : S → c.TotalSpace (F := F)) ∧
      ∃ d : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) S Y ∞, ∀ z,d z=e.symm z := by
  let := (𝒜).chartedSpace
  have hl := hp.comp e.symm.isLocalHomeomorph
  let := (overBase E hl).chartedSpace
  let := (overBase E hl).isManifold
  have he : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm :=
    (ContMDiff.iff_comp_isImmersion hi.isImmersion).mpr ⟨e.symm.continuous,over_smooth E hl⟩
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e := by
    apply over_lift E hl e.continuous
    exact hi.contMDiff.congr (fun y ↦ congrArg p (e.symm_apply_apply y))
  refine ⟨(overBase E hl).chartedSpace,(overBase E hl).isManifold,
    ⟨c.horizontal_immersion E hc ha hl Subtype.val ?_,IsEmbedding.subtypeVal⟩,
    ⟨e.symm.toEquiv,he,hf⟩,fun z ↦ rfl⟩
  intro y
  obtain ⟨i,v,hv⟩ := hg (e.symm y)
  refine ⟨i,v,?_⟩
  filter_upwards [e.symm.continuous.continuousAt.eventually hv] with z hz
  rw [e.apply_symm_apply] at hz
  exact hz

def baseDomain (i : ι) : Opens X := ⟨c.U i,c.isOpen_U i⟩

theorem plaque_embedded (i : ι) (v : F) : letI := (𝒜).chartedSpace
    ∃ (_ : ChartedSpace E ↥(c.horizontalPlaque i v)),
      IsManifold 𝓘(ℝ,E) ∞ ↥(c.horizontalPlaque i v) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,E × H) ∞
        (Subtype.val : ↥(c.horizontalPlaque i v) → c.TotalSpace (F := F)) ∧
      ∃ d : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ↥(c.horizontalPlaque i v) (c.baseDomain i) ∞,
        ∀ z,(d z).val=c.projection z.val := by
  let := (𝒜).chartedSpace
  let e : ↥(c.baseDomain i) ≃ₜ c.horizontalPlaque i v := c.plaqueEquiv i v
  obtain ⟨a,b,h,d,hd⟩ := c.horizontal_graph E hc ha e Subtype.val
    (c.isOpen_U i).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (Manifold.IsSmoothEmbedding.of_opens (c.baseDomain i))
    (fun _ ↦ ⟨i,v,Eventually.of_forall fun z ↦ ⟨z.property,c.point_triv i v z⟩⟩)
  refine ⟨a,b,h,d,fun z ↦ ?_⟩
  rw [hd]
  exact congrArg (fun y ↦ c.projection y.val) (e.apply_symm_apply z)

end ANNS.CousinData.Cocycle
