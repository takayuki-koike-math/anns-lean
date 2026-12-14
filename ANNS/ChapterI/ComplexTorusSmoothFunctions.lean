module

public import ANNS.ChapterI.ComplexTorusManifold
public import ANNS.ChapterI.TorusComplexDerivatives
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-! # Native smooth torus functions and the existing periodic function space

This is an equivalence with the actual `ContMDiffMap` space for the quotient
atlas. The derivative comparison below uses mathlib's manifold derivative
and the differential of the actual quotient projection.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped ContDiff Manifold

namespace ANNS.ComplexTorusNative
open WeakWirtinger

abbrev SmoothFunction (n : ℕ) :=
  C^∞⟮𝓘(ℝ,Space n),TorusL2.Torus (2*n);𝓘(ℝ,ℂ),ℂ⟯

instance complexSMul (n : ℕ) : SMul ℂ (SmoothFunction n) :=
  ⟨fun c f ↦ ⟨fun x ↦ c*f x,by
    let L : ℂ →L[ℝ] ℂ := (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
    exact L.contDiff.contMDiff.comp f.property⟩⟩

instance complexModule (n : ℕ) : Module ℂ (SmoothFunction n) :=
  Function.Injective.module ℂ ContMDiffMap.coeFnAddMonoidHom ContMDiffMap.coe_injective (fun _ _ ↦ rfl)

def smoothFunctionEquiv (n : ℕ) : TorusSmooth.space (2*n) ≃ₗ[ℂ] SmoothFunction n where
  toFun f := ⟨f.val,contMDiff_iff_real_lift.mpr f.property⟩
  invFun f := ⟨⟨f,f.property.continuous⟩,contMDiff_iff_real_lift.mp f.property⟩
  left_inv f := by rfl
  right_inv f := by rfl
  map_add' f g := by rfl
  map_smul' c f := by rfl

theorem smoothFunctionEquiv_apply {n : ℕ} (f : TorusSmooth.space (2*n))
    (x : TorusL2.Torus (2*n)) : smoothFunctionEquiv n f x=f.val x := rfl

theorem mfderiv_quotient_lift {n : ℕ} (f : SmoothFunction n) (x v : Space n) :
    mfderiv 𝓘(ℝ,Space n) 𝓘(ℝ,ℂ) f (ComplexTorus.quotient n x)
      (mfderiv 𝓘(ℝ,Space n) 𝓘(ℝ,Space n) (ComplexTorus.quotient n) x v)=
        fderiv ℝ (f ∘ ComplexTorus.quotient n) x v := by
  have h := mfderiv_comp x
    (f.property.contMDiffAt.mdifferentiableAt (by simp))
    ((quotient_contMDiff n).contMDiffAt.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact (congrArg (fun L : Space n →L[ℝ] ℂ ↦ L v) h).symm

theorem mfderiv_eq_periodic_derivative {n : ℕ} (f : TorusSmooth.space (2*n))
    (x v : Space n) :
    mfderiv 𝓘(ℝ,Space n) 𝓘(ℝ,ℂ) (smoothFunctionEquiv n f) (ComplexTorus.quotient n x)
      (mfderiv 𝓘(ℝ,Space n) 𝓘(ℝ,Space n) (ComplexTorus.quotient n) x v)=
        (TorusSmooth.derivative (ComplexTorus.coordinates n v) f).val
          (ComplexTorus.quotient n x) := by
  rw [mfderiv_quotient_lift]
  exact (congrFun (TorusWirtinger.complexCover_derivative v f) x).symm

end ANNS.ComplexTorusNative
