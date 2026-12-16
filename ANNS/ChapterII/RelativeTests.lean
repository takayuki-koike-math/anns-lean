module

public import ANNS.ChapterII.RelativeForms
public import ANNS.ChapterII.LocalDRBidualComparison

/-! # ANNS II.3.73–74. The support constraint on the dual-bundle LF model on any open. -/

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

open CompactMV
namespace Relative

variable {U V : Opens M}

open BundleConnection
abbrev test (U : Opens M) (p : ℕ) := OpenTests (dualCenters c hc A) U p

def globalTest (p : ℕ) :
    BundleConnection.Forms (dualCenters c hc A) p ≃ₗ[ℂ] Open.Space A ⊤ p :=
  (c.bidualFormsEquiv hc A p).trans (Open.globalEquiv A p).symm

theorem test_mem (U : Opens M) (p : ℕ) (η : BundleConnection.Forms (dualCenters c hc A) p) :
    η ∈ ((dualCenters c hc A).formCover (Fin p)).openCompactSections U ↔
      globalTest c hc A p η ∈ (forms c hc A).Term (withinOpen U) p := by
  let C := (dualCenters c hc A).formCover (Fin p)
  rw [forms_support]
  change _ ↔ IsCompact (closure {x | (c.bidualFormsEquiv hc A p η).val x ≠ 0}) ∧
      closure {x | (c.bidualFormsEquiv hc A p η).val x ≠ 0} ⊆ U
  rw [← bidual_support]
  constructor
  · rintro ⟨S,hS,h⟩
    have hs := (C.mem_supported_iff S.isCompact.isClosed η).mp h
    exact ⟨S.isCompact.of_isClosed_subset isClosed_closure hs,hs.trans hS⟩
  · rintro ⟨h,r⟩
    exact ⟨⟨C.closedSupport η,h⟩,r,(C.mem_supported_iff isClosed_closure η).mpr Set.Subset.rfl⟩

def testTerm (U : Opens M) (p : ℕ) :
    test c hc A U p ≃ₗ[ℂ] (forms c hc A).Term (withinOpen U) p where
  toFun s := ⟨globalTest c hc A p s.val,(test_mem c hc A U p s.val).mp s.property⟩
  invFun s := ⟨(globalTest c hc A p).symm s.val,by
    rw [test_mem,LinearEquiv.apply_symm_apply]
    exact s.property⟩
  left_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (LinearEquiv.apply_symm_apply _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem testTerm_extend (i : U ≤ V) (p : ℕ) (s : test c hc A U p) :
    testTerm c hc A V p (((dualCenters c hc A).formCover (Fin p)).openInclusion U V i s) =
      (forms c hc A).enlarge (Diagram.openInclusion i) p (testTerm c hc A U p s) := rfl

end Relative

end ANNS.ChapterII.LocalDeRham
