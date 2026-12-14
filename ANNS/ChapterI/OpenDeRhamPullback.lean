module

public import ANNS.ChapterI.OpenFormPullback

/-! # Pullback on the actual de Rham quotient of open sets -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff Topology

namespace ANNS.OpenEuclideanForms

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  (U : Opens E) (W : Opens V) {p : ℕ}

local instance : AddCommGroup (d (F := F) (p := p) U).ker := (d (F := F) (p := p) U).ker.addCommGroup
local instance : Module ℂ (d (F := F) (p := p) U).ker := (d (F := F) (p := p) U).ker.module
local instance : AddCommGroup (d (F := F) (p := p) W).ker := (d (F := F) (p := p) W).ker.addCommGroup
local instance : Module ℂ (d (F := F) (p := p) W).ker := (d (F := F) (p := p) W).ker.module

variable (f : E → V) (hf : ContDiffOn ℝ ∞ f U) (hm : MapsTo f U W)

def pullbackCycles : (d (F := F) (p := p) W).ker →ₗ[ℂ] (d (F := F) (p := p) U).ker where
  toFun η := ⟨pullback U W f hf hm η.val,by
    change d U (pullback U W f hf hm η.val)=0
    rw [pullback_d,show d W η.val=0 from η.property,map_zero]⟩
  map_add' η θ := Subtype.ext ((pullback U W f hf hm).map_add η.val θ.val)
  map_smul' c η := Subtype.ext ((pullback U W f hf hm).map_smul c η.val)

theorem pullback_boundary (η : Space (F := F) W p) :
    pullbackCycles U W f hf hm (boundary W η)=boundary U (pullback U W f hf hm η) := by
  apply Subtype.ext
  exact (pullback_d U W f hf hm η).symm

def cohomologyPullback : PositiveCohomology (F := F) W p →ₗ[ℂ]
    PositiveCohomology (F := F) U p :=
  (boundary (F := F) (p := p) W).range.mapQ (boundary (F := F) (p := p) U).range
    (pullbackCycles U W f hf hm) (by
      rintro _ ⟨η,rfl⟩
      exact ⟨pullback U W f hf hm η,(pullback_boundary U W f hf hm η).symm⟩)

theorem cohomologyPullback_mk (η : (d (F := F) (p := p+1) W).ker) :
    cohomologyPullback U W f hf hm (Submodule.Quotient.mk η)=
      Submodule.Quotient.mk (pullbackCycles U W f hf hm η) := rfl

end ANNS.OpenEuclideanForms
