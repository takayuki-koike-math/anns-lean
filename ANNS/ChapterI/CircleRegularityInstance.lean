module

public import ANNS.ChapterI.CircleDerivativeDecomposition
public import ANNS.ChapterI.SmoothEllipticDecomposition

/-! # The general native smooth-regularity premise is proved for circle D^m

This consumer checks the bridge from the actual Fourier regularity proof
to the general chart-defined operator and Sobolev spaces. It discharges,
rather than assumes, the regularity premise for every pure derivative order.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle MeasureTheory
open scoped lp ContDiff Manifold Classical

namespace ANNS.CircleStandard
open CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩
local notation "C₀" => bundleCover (2*Real.pi)

variable (P : SquareSmoothPartition (E := Fin 1 → ℝ) (fun j ↦ ((C₀).chart j).source))

theorem derivativeBundle_regular (m : ℕ) : (C₀).SobolevSmoothRegularity P (derivativeBundleOperator m) := by
  intro u f h
  obtain ⟨f₀,rfl⟩ := (smoothFamilyEquiv C₀).surjective f
  simp only [smoothFamilyEquiv_apply] at h ⊢
  have H := congrArg (sobolevFourierEquiv C₀ P 0) h
  rw [derivativeBundleOperator_sobolev,sobolevFourierEquiv_inclusion] at H
  obtain ⟨g,hg,hDg⟩ := derivative_regular 0 m (sobolevFourierEquiv C₀ P (0+m) u) f₀ H
  refine ⟨smoothFamily C₀ g,?_,?_⟩
  · apply (sobolevFourierEquiv C₀ P (0+m)).injective
    rw [sobolevFourierEquiv_inclusion,hg]
  · rw [derivativeBundleOperator_map,familyDerivative_smoothFamily,hDg]

def derivativeBundle_kernelEquiv (m : ℕ) :
    (derivativeBundleOperator m).map.ker ≃ₗ[ℂ]
      ((C₀).differentialSobolev P (derivativeBundleOperator m) 0).ker :=
  (C₀).differentialSmooth_kernelEquiv P (derivativeBundleOperator m) (derivativeBundle_regular P m)

end ANNS.CircleStandard
