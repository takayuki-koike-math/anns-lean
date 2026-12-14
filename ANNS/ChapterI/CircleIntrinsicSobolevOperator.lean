module

public import ANNS.ChapterI.CircleEllipticRegularity
public import ANNS.ChapterI.CircleScalarSymbols
public import ANNS.ChapterI.CircleSobolevIdentification
public import ANNS.ChapterI.DifferentialSobolevExtension

/-! # The Fourier operator is the actual bundle Sobolev operator

The equality is on the actual smooth sections first and then on their
completions by density. The coefficients and intrinsic symbol are the ones
constructed in I.8.26–27. Every square partition for the circle cover is allowed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open Set Function Topology Bundle MeasureTheory
open scoped lp ContDiff Manifold Classical

namespace ANNS.CircleStandard
open CircleSobolev CircleOperators
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def scalarBundleOperator (m : ℕ) (a : Fin (m+1) → smoothCircle) :
    (bundleCover (2*Real.pi)).DifferentialOperator m :=
  differentialOperator 1 m (scalarCoefficients m a)

theorem scalarBundleOperator_family (m : ℕ) (a : Fin (m+1) → smoothCircle) (f : smoothCircle) :
    (scalarBundleOperator m a).map (smoothFamily (bundleCover (2*Real.pi)) f)=
      smoothFamily (bundleCover (2*Real.pi)) (smoothOperator m a f) := by
  change sectionOperator 1 m (scalarCoefficients m a)
    (vectorSmoothFamily 1 (vectorBundleCover (2*Real.pi) 1) (fun _ ↦ f))=_
  rw [sectionOperator_family]
  apply (bundleCover (2*Real.pi)).glue_injective
  funext x i
  change (vectorBundleCover (2*Real.pi) 1).glue
    (vectorSmoothFamily 1 (vectorBundleCover (2*Real.pi) 1)
      (smoothMatrixOperator 1 m (scalarCoefficients m a) (fun _ ↦ f))) x i=_
  rw [glue_vectorSmoothFamily,glue_smoothFamily]
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  exact congrArg (fun h : smoothCircle ↦ h.val x) (scalarOperator_coe m a f)

variable (P : SquareSmoothPartition (E := Fin 1 → ℝ) (fun j ↦ ((bundleCover (2*Real.pi)).chart j).source))

theorem scalarSobolev_fourier (k m : ℕ) (a : Fin (m+1) → smoothCircle)
    (u : (bundleCover (2*Real.pi)).SobolevSpace P (k+m)) :
    sobolevFourierEquiv (bundleCover (2*Real.pi)) P k
      ((bundleCover (2*Real.pi)).differentialSobolev P (scalarBundleOperator m a) k u)=
        sobolevOperator k m a (sobolevFourierEquiv (bundleCover (2*Real.pi)) P (k+m) u) := by
  refine ((bundleCover (2*Real.pi)).sobolevInclusion_dense P (k+m)).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨s,rfl⟩
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv (bundleCover (2*Real.pi))).surjective s
  simp only [smoothFamilyEquiv_apply]
  rw [SmoothBundle.CoordinateCover.differentialSobolev_inclusion,scalarBundleOperator_family,
    sobolevFourierEquiv_inclusion,sobolevFourierEquiv_inclusion,sobolevOperator_smooth]

theorem scalarSobolev_regular (k m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0)
    (u : (bundleCover (2*Real.pi)).SobolevSpace P (k+(m+1))) (f : smoothCircle)
    (hf : (bundleCover (2*Real.pi)).differentialSobolev P (scalarBundleOperator (m+1) a) k u=
      (bundleCover (2*Real.pi)).sobolevInclusion P k (smoothFamily (bundleCover (2*Real.pi)) f)) :
    ∃ g : smoothCircle,(bundleCover (2*Real.pi)).sobolevInclusion P (k+(m+1))
      (smoothFamily (bundleCover (2*Real.pi)) g)=u ∧ smoothOperator (m+1) a g=f := by
  have H := congrArg (sobolevFourierEquiv (bundleCover (2*Real.pi)) P k) hf
  rw [scalarSobolev_fourier,sobolevFourierEquiv_inclusion] at H
  obtain ⟨g,hg,hPg⟩ := scalarElliptic_regular k m a ha _ f H
  refine ⟨g,?_,hPg⟩
  apply (sobolevFourierEquiv (bundleCover (2*Real.pi)) P (k+(m+1))).injective
  rw [sobolevFourierEquiv_inclusion,hg]

end ANNS.CircleStandard
