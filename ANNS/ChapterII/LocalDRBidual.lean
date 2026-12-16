module

public import ANNS.ChapterII.LocalDRDeRham
public import ANNS.ChapterI.FlatBidualDifferential
public import ANNS.ChapterI.NativeCompactSupportDual

/-! # ANNS II.3.65, II.3.73. The compact primal complex is the Chapter I test complex for the dual cocycle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open BundleConnection

abbrev dualCenters := c.dualAdaptedCenters hc A
abbrev tests (p : ℕ) := OpenTests (dualCenters c hc A) ⊤ p

local instance : ∀ p, AddCommGroup (tests c hc A p) := fun _ ↦ inferInstance
local instance : ∀ p, Module ℂ (tests c hc A p) := fun _ ↦ inferInstance

omit [T2Space M] [SigmaCompactSpace M] in
theorem bidual_support (p : ℕ) (η : BundleConnection.Forms (dualCenters c hc A) p) :
    ((dualCenters c hc A).formCover (Fin p)).closedSupport η =
      closure {x | (c.bidualFormsEquiv hc A p η).val x ≠ 0} := by
  apply congrArg closure
  ext x
  exact not_congr (FlatDualCoefficients.formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p) r).map_eq_zero_iff.symm

theorem bidual_mem (p : ℕ) (η : BundleConnection.Forms (dualCenters c hc A) p) :
    η ∈ ((dualCenters c hc A).formCover (Fin p)).openCompactSections ⊤ ↔
      c.bidualFormsEquiv hc A p η ∈ Forms.compact A p := by
  rw [Forms.mem_compact,← bidual_support,← SmoothBundle.CoordinateCover.mem_compactSections_iff]
  constructor
  · rintro ⟨K,_,hK⟩
    exact ⟨K,K.isCompact,hK⟩
  · rintro ⟨K,hK,h⟩
    exact ⟨⟨K,hK⟩,Set.subset_univ _,h⟩

def testEquiv (p : ℕ) : tests c hc A p ≃ₗ[ℂ] Forms.compact A p where
  toFun s := ⟨c.bidualFormsEquiv hc A p s.val,(bidual_mem c hc A p _).mp s.property⟩
  invFun s := ⟨(c.bidualFormsEquiv hc A p).symm s.val,by
    rw [bidual_mem,LinearEquiv.apply_symm_apply]
    exact s.property⟩
  left_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (LinearEquiv.apply_symm_apply _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

end ANNS.ChapterII.LocalDeRham
