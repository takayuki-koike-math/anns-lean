module

public import ANNS.ChapterI.CechDeRhamFirstComparison

/-! # I.8.54 and Appendix A.1 in degree zero

On a cover by connected open sets, globally closed zero-forms are identified
with the kernel of the literal constant Cech coboundary. No positive-degree
exactness, finite-dimensional base, completeness or nonempty-cover hypothesis
is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace

namespace ANNS.CechDeRham

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : ι → Opens E)

def zeroEdgeCycles : Submodule ℂ (Cochain (F := F) U 0 0) :=
  (coboundary U 0 0).ker ⊓ (differential U 0 0).ker

local instance : AddCommGroup (zeroEdgeCycles (F := F) U) := (zeroEdgeCycles (F := F) U).addCommGroup
local instance : Module ℂ (zeroEdgeCycles (F := F) U) := (zeroEdgeCycles (F := F) U).module
local instance : AddCommGroup (constantCoboundary (F := F) U 0).ker :=
  (constantCoboundary (F := F) U 0).ker.addCommGroup
local instance : Module ℂ (constantCoboundary (F := F) U 0).ker :=
  (constantCoboundary (F := F) U 0).ker.module

def globalZeroCyclesToEdge : OpenDeRham.cycles (F := F) (ambient U) 0 →ₗ[ℂ] zeroEdgeCycles (F := F) U :=
  ((augmentation U 0).comp (OpenDeRham.cycles (F := F) (ambient U) 0).subtype).codRestrict _ (fun a ↦ by
    constructor
    · exact augmentation_closed U 0 a.val
    · change differential U 0 0 (augmentation U 0 a.val)=0
      rw [augmentation_d,show OpenEuclideanForms.d (ambient U) a.val=0 from a.property,map_zero])

def globalZeroEdgeEquiv : OpenDeRham.cycles (F := F) (ambient U) 0 ≃ₗ[ℂ] zeroEdgeCycles (F := F) U :=
  LinearEquiv.ofBijective (globalZeroCyclesToEdge U) ⟨by
    intro a b h
    exact Subtype.ext (augmentation_injective U 0 (congrArg Subtype.val h)),by
    intro c
    let a := (augmentationEquiv (F := F) U 0).symm ⟨c.val,c.property.1⟩
    have ha : augmentation U 0 a=c.val :=
      congrArg Subtype.val ((augmentationEquiv (F := F) U 0).apply_symm_apply ⟨c.val,c.property.1⟩)
    have hd : OpenDeRham.d (ambient U) 0 a=0 := by
      apply augmentation_injective U 1
      change augmentation U 1 (OpenEuclideanForms.d (ambient U) a)=augmentation U 1 0
      rw [map_zero,← augmentation_d,ha]
      exact c.property.2
    exact ⟨⟨a,hd⟩,Subtype.ext ha⟩⟩

def constantZeroCyclesToEdge : (constantCoboundary (F := F) U 0).ker →ₗ[ℂ] zeroEdgeCycles (F := F) U :=
  ((constantCochain U 0).comp (constantCoboundary (F := F) U 0).ker.subtype).codRestrict _ (fun a ↦ by
    constructor
    · change coboundary U 0 0 (constantCochain U 0 a.val)=0
      rw [← constantCochain_coboundary,a.property,map_zero]
    · exact constantCochain_closed U 0 a.val)

def constantZeroEdgeEquiv
    (hU : ∀ t : Fin 1 → ι,IsPreconnected (intersection U t : Set E)) :
    (constantCoboundary (F := F) U 0).ker ≃ₗ[ℂ] zeroEdgeCycles (F := F) U :=
  LinearEquiv.ofBijective (constantZeroCyclesToEdge U) ⟨by
    intro a b h
    exact Subtype.ext (constantCochain_injective U 0 (congrArg Subtype.val h)),by
    intro c
    let a := columnZeroEquiv (F := F) U 0 hU ⟨c.val,c.property.2⟩
    have ha : constantCochain U 0 a=c.val :=
      congrArg Subtype.val ((columnZeroEquiv (F := F) U 0 hU).symm_apply_apply ⟨c.val,c.property.2⟩)
    have hd : constantCoboundary U 0 a=0 := by
      apply constantCochain_injective U 1
      rw [constantCochain_coboundary,ha,map_zero]
      exact c.property.1
    exact ⟨⟨a,hd⟩,Subtype.ext ha⟩⟩

def zeroCohomologyComparison
    (hU : ∀ t : Fin 1 → ι,IsPreconnected (intersection U t : Set E)) :
    OpenDeRham.Cohomology (F := F) (ambient U) 0 ≃ₗ[ℂ] (constantCoboundary (F := F) U 0).ker :=
  (Submodule.quotEquivOfEqBot (OpenDeRham.boundaries (F := F) (ambient U) 0) rfl).trans
    ((globalZeroEdgeEquiv U).trans (constantZeroEdgeEquiv U hU).symm)

end ANNS.CechDeRham
