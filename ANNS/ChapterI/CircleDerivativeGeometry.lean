module

public import ANNS.ChapterI.CircleSmoothRange

/-! # Weak circle derivatives and the native bundle differential operator

The pure derivative is an actual `CoordinateCover.DifferentialOperator` with
its intrinsic elliptic symbol. Its smooth action, completed Sobolev action
and maximal L² weak domain agree with the operators used in the adjoint
and Green theorems. Every square partition for the standard cover is allowed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open Set Function Topology Bundle MeasureTheory
open scoped lp ContDiff Manifold Classical ComplexConjugate

namespace ANNS.CircleStandard
open CircleSobolev CircleOperators
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩
local notation "C₀" => bundleCover (2*Real.pi)

def pureDerivativeCoefficients (m : ℕ) (j : Fin (m+1)) : smoothCircle :=
  if j=Fin.last m then smoothFourierMonomial 0 else 0

theorem pureDerivativeCoefficients_apply (m : ℕ) (j : Fin (m+1)) (x : AddCircle (2*Real.pi)) :
    (pureDerivativeCoefficients m j).val x=if j=Fin.last m then 1 else 0 := by
  by_cases h : j=Fin.last m <;> simp [pureDerivativeCoefficients,h,smoothFourierMonomial]

theorem smoothOperator_pure (m : ℕ) (f : smoothCircle) :
    smoothOperator m (pureDerivativeCoefficients m) f=smoothDerivative m f := by
  apply smoothCircle_ext_lift
  intro t
  rw [smoothOperator_coe,smoothDerivative_coe]
  simp [applyOperator,pureDerivativeCoefficients_apply,ite_mul]

def derivativeBundleOperator (m : ℕ) : (C₀).DifferentialOperator m :=
  scalarBundleOperator m (pureDerivativeCoefficients m)

theorem derivativeBundleOperator_map (m : ℕ) :
    (derivativeBundleOperator m).map=familyDerivative C₀ m := by
  apply LinearMap.ext
  intro s
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv C₀).surjective s
  change (scalarBundleOperator m _).map (smoothFamily C₀ f)=familyDerivative C₀ m (smoothFamily C₀ f)
  rw [scalarBundleOperator_family,smoothOperator_pure,familyDerivative_smoothFamily]

theorem derivativeBundleOperator_elliptic (m : ℕ) :
    IntrinsicallyElliptic 1 m (scalarCoefficients m (pureDerivativeCoefficients m)) := by
  rw [scalar_elliptic_iff]
  intro x
  simp [pureDerivativeCoefficients_apply]

theorem derivativeBundleOperator_range_closed {m : ℕ} (hm : 0 < m) :
    IsClosed ((derivativeBundleOperator m).map.range : Set (C₀).compatible) := by
  rw [derivativeBundleOperator_map]
  exact familyDerivative_range_closed C₀ hm

theorem derivativeBundleOperator_range_iff_l2 (m : ℕ) (s : (C₀).compatible) :
    s ∈ (derivativeBundleOperator m).map.range ↔ familyL2 C₀ s ∈ (circleDerivative m).toFun.range := by
  rw [derivativeBundleOperator_map]
  exact familyDerivative_range_iff_l2 C₀ m s

variable (P : SquareSmoothPartition (E := Fin 1 → ℝ) (fun j ↦ ((C₀).chart j).source))

theorem derivativeBundleOperator_sobolev (k m : ℕ) (u : (C₀).SobolevSpace P (k+m)) :
    sobolevFourierEquiv C₀ P k ((C₀).differentialSobolev P (derivativeBundleOperator m) k u)=
      derivative k m (sobolevFourierEquiv C₀ P (k+m) u) := by
  refine ((C₀).sobolevInclusion_dense P (k+m)).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨s,rfl⟩
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv C₀).surjective s
  simp only [smoothFamilyEquiv_apply]
  rw [SmoothBundle.CoordinateCover.differentialSobolev_inclusion,derivativeBundleOperator_map,
    familyDerivative_smoothFamily,sobolevFourierEquiv_inclusion,sobolevFourierEquiv_inclusion,
    derivative_smooth]

theorem weakCircleDerivative_iff_chart (m : ℕ) (u v : CircleL2) :
    HasWeakCircleDerivative m u v ↔ ∃ w : (C₀).SobolevSpace P (0+m),
      sobolevCircleL2 C₀ P (0+m) w=u ∧
        zeroFourierEquiv (sobolevFourierEquiv C₀ P 0
          ((C₀).differentialSobolev P (derivativeBundleOperator m) 0 w))=v := by
  rw [weakCircleDerivative_iff_sobolev]
  constructor
  · rintro ⟨z,hz,hd⟩
    refine ⟨(sobolevFourierEquiv C₀ P (0+m)).symm z,?_,?_⟩
    · change toCircleL2 (0+m) (sobolevFourierEquiv C₀ P (0+m)
        ((sobolevFourierEquiv C₀ P (0+m)).symm z))=u
      rwa [ContinuousLinearEquiv.apply_symm_apply]
    · rwa [derivativeBundleOperator_sobolev,ContinuousLinearEquiv.apply_symm_apply]
  · rintro ⟨w,hw,hd⟩
    refine ⟨sobolevFourierEquiv C₀ P (0+m) w,hw,?_⟩
    rwa [derivativeBundleOperator_sobolev] at hd

end ANNS.CircleStandard
