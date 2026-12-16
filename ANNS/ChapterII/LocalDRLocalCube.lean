module

public import ANNS.ChapterII.LocalDRCurrents
public import ANNS.ChapterI.NativeFiniteDiffeomorphicCover
public import ANNS.ChapterI.OpenRectangleCover
public import ANNS.ChapterI.OpenChartPreimageHomeomorph

/-! # ANNS II.3.65, II.3.73. Contractible open rectangles inside an adapted chart form a basis. -/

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

open BundleConnection

omit [T2Space M] [SigmaCompactSpace M] in
theorem shrink_cube (U : Opens M) (x : M) (hx : x ∈ U) :
    ∃ V : Opens M, x ∈ V ∧ V ≤ U ∧ ContractibleSpace V ∧ HasDiffeomorphicCubeChart c hc A V := by
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  let χ := A.chart j
  have hs : x ∈ χ.source := hj
  let W := OpenChartDomains.image χ U
  have hW : χ x ∈ W :=
    ⟨χ.map_source hs,show χ.symm (χ x) ∈ U by rw [χ.left_inv hs]; exact hx⟩
  rw [← OpenRectangle.cover_ambient W] at hW
  obtain ⟨t,ht⟩ := Opens.mem_iSup.mp hW
  let V := OpenRectangle.cover W t
  let a := t.val.1
  let b := t.val.2
  have hab : ∀ i,a i < b i := t.property.1
  have hv : (V : Set (Fin n → ℝ)) ⊆ χ.target := fun _ h ↦ (t.property.2 h).1
  have hvx : χ x ∈ V := ht
  have hcV : Convex ℝ (V : Set (Fin n → ℝ)) := by
    intro y hy z hz s t hs ht hst i
    exact convex_Ioo (𝕜 := ℝ) (a i) (b i) (hy i) (hz i) hs ht hst
  let : ContractibleSpace V := hcV.contractibleSpace ⟨χ x,hvx⟩
  refine ⟨OpenChartDomains.preimage χ V,⟨hs,hvx⟩,
    OpenChartDomains.preimage_le_of_le_image χ U V t.property.2,
    OpenChartDomains.preimage_contractible χ V hv,
    j,OpenChartDomains.preimage_source χ V,OpenRectangle.cube a b hab,
    OpenRectangle.cube_smooth a b hab,OpenRectangle.cube_symm_smooth a b hab,?_,rfl⟩
  exact (OpenChartDomains.image_preimage χ V hv).symm

end ANNS.ChapterII.LocalDeRham
