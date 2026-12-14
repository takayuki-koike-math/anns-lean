module

public import ANNS.ChapterI.CircleScalarSmoothGreen
public import ANNS.ChapterI.CircleRegularityInstance
public import ANNS.ChapterI.CircleIntrinsicElliptic

/-! # Variable-coefficient weak regularity in the native circle bundle spaces

The weak L² domain is the actual chart-defined Sobolev completion, for every
square partition. Smooth regularity and finite smooth kernel have no remaining
analytic input in this positive-order scalar circle case.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle MeasureTheory
open scoped lp ContDiff Manifold Classical

namespace ANNS.CircleStandard
open CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩
local notation "C₀" => bundleCover (2*Real.pi)

variable (P : SquareSmoothPartition (E := Fin 1 → ℝ) (fun j ↦ ((C₀).chart j).source))

theorem weakScalar_iff_chart (m : ℕ) (a : Fin (m+1) → smoothCircle)
    (ha : ∀ x,(a (Fin.last m)).val x ≠ 0) (u v : CircleL2) :
    HasWeakScalarEquation m a u v ↔ ∃ w : (C₀).SobolevSpace P (0+m),
      sobolevCircleL2 C₀ P (0+m) w=u ∧
        zeroFourierEquiv (sobolevFourierEquiv C₀ P 0
          ((C₀).differentialSobolev P (scalarBundleOperator m a) 0 w))=v := by
  rw [weakScalar_iff_sobolev m a ha]
  constructor
  · rintro ⟨z,hz,hd⟩
    refine ⟨(sobolevFourierEquiv C₀ P (0+m)).symm z,?_,?_⟩
    · change toCircleL2 (0+m) (sobolevFourierEquiv C₀ P (0+m)
        ((sobolevFourierEquiv C₀ P (0+m)).symm z))=u
      rwa [ContinuousLinearEquiv.apply_symm_apply]
    · rwa [scalarSobolev_fourier,ContinuousLinearEquiv.apply_symm_apply]
  · rintro ⟨w,hw,hd⟩
    refine ⟨sobolevFourierEquiv C₀ P (0+m) w,hw,?_⟩
    rwa [scalarSobolev_fourier] at hd

theorem scalarBundle_regular (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) :
    (C₀).SobolevSmoothRegularity P (scalarBundleOperator (m+1) a) := by
  intro u f h
  obtain ⟨f₀,rfl⟩ := (smoothFamilyEquiv C₀).surjective f
  simp only [smoothFamilyEquiv_apply] at h ⊢
  obtain ⟨g,hg,hAg⟩ := scalarSobolev_regular P 0 m a ha u f₀ h
  refine ⟨smoothFamily C₀ g,hg,?_⟩
  rw [scalarBundleOperator_family,hAg]

def scalarBundle_kernelEquiv (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) :
    (scalarBundleOperator (m+1) a).map.ker ≃ₗ[ℂ]
      ((C₀).differentialSobolev P (scalarBundleOperator (m+1) a) 0).ker :=
  (C₀).differentialSmooth_kernelEquiv P (scalarBundleOperator (m+1) a)
    (scalarBundle_regular P m a ha)

include P in
theorem scalarBundle_kernel_finite (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) :
    FiniteDimensional ℂ (scalarBundleOperator (m+1) a).map.ker := by
  let : FiniteDimensional ℂ ((C₀).differentialSobolev P (scalarBundleOperator (m+1) a) 0).ker :=
    scalarSobolev_kernel_finite P 0 m a ha
  exact (scalarBundle_kernelEquiv P m a ha).symm.finiteDimensional

end ANNS.CircleStandard
