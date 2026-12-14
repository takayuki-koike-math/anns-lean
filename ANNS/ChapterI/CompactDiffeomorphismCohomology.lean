module

public import ANNS.ChapterI.CompactSmoothPullback

/-! # Compactly supported de Rham cohomology under smooth coordinate changes

The maps on kernels and quotients are induced by actual derivative pullback.
Smoothness of the homeomorphism and its inverse is the only differential
hypothesis. Neither a cochain identity nor a cohomology isomorphism is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactFormPullback
open CompactDeRham

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : Opens E) (W : Opens V) (e : E ≃ₜ V)
    (he : ContDiff ℝ ∞ (e : E → V)) (hm : ∀ x,e x ∈ W ↔ x ∈ U)

local instance (p : ℕ) : AddCommGroup (cycles (F := F) U p) := (cycles (F := F) U p).addCommGroup
local instance (p : ℕ) : Module ℂ (cycles (F := F) U p) := (cycles (F := F) U p).module
local instance (p : ℕ) : AddCommGroup (cycles (F := F) W p) := (cycles (F := F) W p).addCommGroup
local instance (p : ℕ) : Module ℂ (cycles (F := F) W p) := (cycles (F := F) W p).module

def pullbackCycles (p : ℕ) : cycles (F := F) W p →ₗ[ℂ] cycles (F := F) U p where
  toFun η := ⟨pullback U W e he hm η.val,by
    change d U p (pullback U W e he hm η.val)=0
    rw [pullback_d,show d W p η.val=0 from η.property,map_zero]⟩
  map_add' η ζ := Subtype.ext ((pullback U W e he hm).map_add _ _)
  map_smul' c η := Subtype.ext ((pullback U W e he hm).map_smul _ _)

theorem pullback_boundaries (p : ℕ) :
    boundaries (F := F) W p ≤ (boundaries (F := F) U p).comap (pullbackCycles U W e he hm p) := by
  cases p with
  | zero => exact bot_le
  | succ p =>
    rintro _ ⟨η,rfl⟩
    refine ⟨pullback U W e he hm η,?_⟩
    apply Subtype.ext
    exact pullback_d U W e he hm η

def cohomologyPullback (p : ℕ) : Cohomology (F := F) W p →ₗ[ℂ] Cohomology (F := F) U p :=
  (boundaries (F := F) W p).mapQ (boundaries (F := F) U p)
    (pullbackCycles U W e he hm p) (pullback_boundaries U W e he hm p)

theorem cohomologyPullback_classOf (p : ℕ) (η : cycles (F := F) W p) :
    cohomologyPullback U W e he hm p (classOf W p η)=
      classOf U p (pullbackCycles U W e he hm p η) := rfl

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedSpace ℝ E] [NormedSpace ℝ V] he in
include hm in
theorem inverse_membership (y : V) : e.symm y ∈ U ↔ y ∈ W := by
  rw [← hm (e.symm y),e.apply_symm_apply]

theorem cohomologyPullback_inverse (hi : ContDiff ℝ ∞ (e.symm : V → E))
    (hmi : ∀ y,e.symm y ∈ U ↔ y ∈ W) (p : ℕ) (c : Cohomology (F := F) W p) :
    cohomologyPullback W U e.symm hi hmi p (cohomologyPullback U W e he hm p c)=c := by
  obtain ⟨η,rfl⟩ := classOf_surjective W p c
  rw [cohomologyPullback_classOf,cohomologyPullback_classOf]
  congr 1
  apply Subtype.ext
  exact pullback_inverse U W e he hm hi hmi η.val

def cohomologyEquiv (hi : ContDiff ℝ ∞ (e.symm : V → E)) (p : ℕ) :
    Cohomology (F := F) W p ≃ₗ[ℂ] Cohomology (F := F) U p :=
  { cohomologyPullback U W e he hm p with
    invFun := cohomologyPullback W U e.symm hi (inverse_membership U W e hm) p
    left_inv := cohomologyPullback_inverse U W e he hm hi (inverse_membership U W e hm) p
    right_inv := cohomologyPullback_inverse W U e.symm hi (inverse_membership U W e hm) he hm p }

end ANNS.CompactFormPullback
