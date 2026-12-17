module

public import ANNS.ChapterIII.SmoothRestriction

/-! # ANNS III.1, p.365. Topological identification with a closed subspace of C∞ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 98000

namespace ANNS.ChapterIII.Holomorphic

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Set Filter
open scoped Topology ContDiff

variable {n : ℕ} {V : Opens (H n)}

attribute [local instance] loc

open SmoothFunctions Topology

variable (K : CompactCover (V : Set (H n))) (hK : K.CoversLocally)

def smoothOf (f : AlgebraOn V) : Space V.isOpen K :=
  ⟨fill V f.val, ((analytic_fill f).contDiffOn (n := ∞) V.isOpen.uniqueDiffOn).restrict_scalars ℝ,
    fun _ hx ↦ fill_off _ hx⟩

def restrictKernel : analyticKernel K ≃ₗ[ℂ] AlgebraOn V where
  toFun f := ⟨forgetLM K f.val,f.property⟩
  invFun f := ⟨smoothOf K f,(mem_kernel K).mpr (analytic_fill f)⟩
  left_inv f := by
    apply Subtype.ext
    apply forget_injective K
    apply ContinuousMap.ext
    exact fun x ↦ fill_apply (forgetLM K f.val) x
  right_inv f := Subtype.ext (ContinuousMap.ext (fun x ↦ fill_apply f.val x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hK in
theorem restrictKernel_continuous : Continuous (restrictKernel K) :=
  ((forget_continuous K hK).comp continuous_subtypeVal).subtype_mk _

include hK in
theorem restrictKernel_open : IsOpenMap (restrictKernel K) := by
  let : IsUniformAddGroup C(V,ℂ) := uniform_additive V
  let : CompleteSpace (Space V.isOpen K) := completeSpace V.isOpen K hK
  let : ContinuousSMul ℝ (Space V.isOpen K) := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ (Space V.isOpen K) :=
    (withSeminorms V.isOpen K).toLocallyConvexSpace
  let : IsUniformAddGroup (analyticKernel K) := (analyticKernel K).toAddSubgroup.isUniformAddGroup
  let : CompleteSpace (analyticKernel K) := (kernel_closed K hK).completeSpace_coe
  let : FirstCountableTopology (analyticKernel K) :=
    IsInducing.firstCountableTopology (f := (analyticKernel K).subtype) .subtypeVal
  let : IsUniformAddGroup (AlgebraOn V) :=
    (compactAlgebra V).toSubmodule.toAddSubgroup.isUniformAddGroup
  let : MetrizableSpace (AlgebraOn V) := compactAlgebra_metrizable V
  let : ContinuousSMul ℝ (analyticKernel K) := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ (analyticKernel K) :=
    (PolynormableSpace.withSeminorms ℂ (analyticKernel K)).toLocallyConvexSpace
  let : Module ℝ (AlgebraOn V) := inferInstanceAs (Module ℝ (compactAlgebra V).toSubmodule)
  let : IsScalarTower ℝ ℂ (AlgebraOn V) :=
    inferInstanceAs (IsScalarTower ℝ ℂ (compactAlgebra V).toSubmodule)
  let : ContinuousSMul ℝ (AlgebraOn V) := IsScalarTower.continuousSMul ℂ
  let L : analyticKernel K →L[ℂ] AlgebraOn V :=
    ⟨(restrictKernel K).toLinearMap,restrictKernel_continuous K hK⟩
  have Lo : IsOpenMap (L.restrictScalars ℝ) := by
    refine FrechetOpen.isOpenMap_frechet (E := analyticKernel K) (F := AlgebraOn V)
      (L.restrictScalars ℝ) ?_
    exact (restrictKernel K).surjective
  exact Lo

def kernelEquiv (h : K.CoversLocally) : analyticKernel K ≃L[ℂ] AlgebraOn V where
  toLinearEquiv := restrictKernel K
  continuous_toFun := restrictKernel_continuous K h
  continuous_invFun := (restrictKernel K).toEquiv.continuous_symm_iff.mpr
    (restrictKernel_open K h)

@[simp] theorem kernelEquiv_apply (h : K.CoversLocally) (f : analyticKernel K) (x : V) :
    (kernelEquiv K h f).val x = f.val.val x.val := rfl

end ANNS.ChapterIII.Holomorphic
