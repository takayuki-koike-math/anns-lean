module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # A linear coordinate model with its induced topology -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.LinearInducedTopology

variable {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] (e : E ≃ₗ[ℂ] F)

def Model (_e : E ≃ₗ[ℂ] F) := E
instance modelAdd : AddCommGroup (Model e) := inferInstanceAs (AddCommGroup E)
instance modelModule : Module ℂ (Model e) := inferInstanceAs (Module ℂ E)
instance modelTopology : TopologicalSpace (Model e) := TopologicalSpace.induced e inferInstance

def equiv : Model e ≃L[ℂ] F where
  toLinearEquiv := e
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : F ↦ e (e.symm x))
    simp only [LinearEquiv.apply_symm_apply]
    exact continuous_id

instance modelTopologicalAddGroup [IsTopologicalAddGroup F] : IsTopologicalAddGroup (Model e) where
  continuous_add := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : Model e × Model e ↦ equiv e (x.1+x.2))
    exact (((equiv e).continuous.comp continuous_fst).add
      ((equiv e).continuous.comp continuous_snd)).congr
        (fun x : Model e × Model e ↦ ((equiv e).map_add x.1 x.2).symm)
  continuous_neg := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : Model e ↦ equiv e (-x))
    exact (equiv e).continuous.neg.congr (fun x ↦ ((equiv e).map_neg x).symm)

instance modelContinuousSMul [ContinuousSMul ℂ F] : ContinuousSMul ℂ (Model e) where
  continuous_smul := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : ℂ × Model e ↦ equiv e (x.1 • x.2))
    exact ((continuous_fst : Continuous (fun x : ℂ × Model e ↦ x.1)).smul
      ((equiv e).continuous.comp continuous_snd)).congr
        (fun x : ℂ × Model e ↦ ((equiv e).map_smul x.1 x.2).symm)

instance modelT2 [T2Space F] : T2Space (Model e) :=
  T2Space.of_injective_continuous (equiv e).injective (equiv e).continuous

end ANNS.LinearInducedTopology
