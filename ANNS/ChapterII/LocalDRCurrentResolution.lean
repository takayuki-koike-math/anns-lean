module

public import ANNS.ChapterII.LocalDRCurrents
public import ANNS.ChapterII.LocalDRLocalCube
public import ANNS.ChapterII.LocalDRLocalIdentification
public import ANNS.ChapterI.NativeIntegrationLocalComparison

/-! # ANNS II.3.65, II.3.73. The current resolution, with the same augmentation as forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

open BundleConnection NativeGeometricCurrents

local instance (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,AddCommGroup (NativeGeometricCurrents.Space A
    (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U p) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,Module ℂ (NativeGeometricCurrents.Space A
    (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U p) := fun _ ↦ inferInstance


/-- Only the integration theorem on a single coordinate cube is used. -/
theorem integration_cube_bijective (U : Opens M) (hU : HasDiffeomorphicCubeChart c hc A U)
    (p : ℕ) :
    Function.Bijective (integrationNonnegativeCohomology c hc A O K U p) :=
  integrationNonnegative_of_comparisonOn c hc A O K U
    (comparisonOn_diffeomorphic_cube c hc A O K U hU) p

theorem integration_identifies : (integration c hc A O K).Identifies := by
  apply Diagram.Morphism.identifies_of_local
  intro W x hx
  obtain ⟨U,hxU,i,_,hU⟩ := shrink_cube c hc A W x hx
  refine ⟨U,hxU,i,?_⟩
  have h := NonnegativeCohomology.cyclesMap_zero_bijective
    (NativeOpenFlat.d c hc A U) (NativeOpenFlat.d_square c hc A U)
    (d A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U) (d_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U)
    (geometricIntegration c hc A O K U) (geometricIntegration_d c hc A O K U)
    (integration_cube_bijective c hc A O K U hU 0)
  constructor
  · intro s t hs ht he
    exact congrArg Subtype.val (h.1 (a₁ := ⟨s,hs⟩) (a₂ := ⟨t,ht⟩) (Subtype.ext he))
  · intro t ht
    obtain ⟨s,hs⟩ := h.2 ⟨t,ht⟩
    exact ⟨s.val,s.property,congrArg Subtype.val hs⟩

include O K in
theorem currents_primitives : (currents c hc A).Primitives := by
  intro p W x hx s hs
  obtain ⟨U,hxU,i,hcU,hU⟩ := shrink_cube c hc A W x hx
  let := NativeOpenFlat.contractible_positive c hc A U p
  let := (integration_cube_bijective c hc A O K U hU (p+1)).2.subsingleton
  refine ⟨U,hxU,i,?_⟩
  have hz : ((currents c hc A).d (p+1)).component U
      (((currents c hc A).P (p+1)).restriction U W i s) = 0 := by
    rw [((currents c hc A).d (p+1)).natural,hs,map_zero]
  exact NonnegativeCohomology.primitive_of_subsingleton
    (d A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U) (d_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U) p _ hz

/-- The first map from the flat-section sheaf is integration of its underlying
closed zero-form. Both augmented complexes have the same source. -/
theorem currents_resolution :
    LocalResolution (Coeff M) (localToSmooth 𝓘(ℝ,Fin n → ℝ) M ⊤)
      (currents c hc A).K (integration c hc A O K).aug :=
  (integration c hc A O K).resolution (integration_identifies c hc A O K)
    (currents_primitives c hc A O K)

end ANNS.ChapterII.LocalDeRham
