module

public import ANNS.ChapterI.CircleChartCompletion
public import ANNS.ChapterI.CircleFourierRegularity

/-! # I.8.25 for any actual circle bundle coordinate cover

The Fourier equivalence commutes with the natural order maps. Rellich
compactness and the actual continuous representatives therefore apply to
the existing coordinate-defined Sobolev spaces, without a comparison premise.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.CircleStandard
open CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (C : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := 1) (LineBundle (2*Real.pi)))
    (P : SquareSmoothPartition (E := Fin 1 → ℝ) (fun j ↦ (C.chart j).source))

theorem changeCover_smoothFamily (f : smoothCircle) :
    C.changeCover (bundleCover (2*Real.pi)) (smoothFamily C f)=smoothFamily (bundleCover (2*Real.pi)) f := by
  apply (bundleCover (2*Real.pi)).glue_injective
  rw [C.changeCover_preserves_section]
  funext x
  rw [glue_smoothFamily,glue_smoothFamily]

def sobolevFourierEquiv (k : ℕ) : C.SobolevSpace P k ≃L[ℂ] Space k :=
  (C.sobolevChoiceEquiv (bundleCover (2*Real.pi)) P (bundlePartition (2*Real.pi)) k).trans
    (chartFourierEquiv k)

theorem sobolevFourierEquiv_inclusion (k : ℕ) (f : smoothCircle) :
    sobolevFourierEquiv C P k (C.sobolevInclusion P k (smoothFamily C f))=smoothFourierLM k f := by
  change chartFourierEquiv k (C.sobolevChoiceEquiv (bundleCover (2*Real.pi)) P (bundlePartition (2*Real.pi)) k _)=_
  rw [C.sobolevChoiceEquiv_inclusion,changeCover_smoothFamily,chartFourierEquiv_inclusion]

theorem sobolevFourierEquiv_lower {k l : ℕ} (hkl : k ≤ l) (u : C.SobolevSpace P l) :
    sobolevFourierEquiv C P k (C.sobolevLower P hkl u)=lower hkl (sobolevFourierEquiv C P l u) := by
  refine (C.sobolevInclusion_dense P l).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨s,rfl⟩
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv C).surjective s
  simp only [smoothFamilyEquiv_apply]
  rw [C.sobolevLower_inclusion,sobolevFourierEquiv_inclusion,sobolevFourierEquiv_inclusion]
  apply coefficient_injective k
  funext n
  rw [smoothFourierLM_coefficient,lower_coefficient,smoothFourierLM_coefficient]

theorem sobolevLower_fourier_formula {k l : ℕ} (hkl : k ≤ l) :
    C.sobolevLower P hkl=(sobolevFourierEquiv C P k).symm.toContinuousLinearMap.comp
      ((lower hkl).comp (sobolevFourierEquiv C P l).toContinuousLinearMap) := by
  ext u
  apply (sobolevFourierEquiv C P k).injective
  change sobolevFourierEquiv C P k (C.sobolevLower P hkl u)=
    sobolevFourierEquiv C P k ((sobolevFourierEquiv C P k).symm (lower hkl (sobolevFourierEquiv C P l u)))
  rw [ContinuousLinearEquiv.apply_symm_apply,sobolevFourierEquiv_lower]

theorem sobolevLower_compact {k l : ℕ} (hkl : k < l) : IsCompactOperator (C.sobolevLower P hkl.le) := by
  rw [sobolevLower_fourier_formula]
  exact ((lower_compact hkl).comp_clm (sobolevFourierEquiv C P l).toContinuousLinearMap).clm_comp
    (sobolevFourierEquiv C P k).symm.toContinuousLinearMap

def sobolevCircleL2 (k : ℕ) : C.SobolevSpace P k →L[ℂ] CircleL2 :=
  (toCircleL2 k).comp (sobolevFourierEquiv C P k).toContinuousLinearMap

theorem sobolevCircleL2_inclusion (k : ℕ) (f : smoothCircle) :
    sobolevCircleL2 C P k (C.sobolevInclusion P k (smoothFamily C f))=
      ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ f.val := by
  change toCircleL2 k (sobolevFourierEquiv C P k _)=_
  rw [sobolevFourierEquiv_inclusion,toCircleL2_smooth]

theorem sobolevCircleL2_injective (k : ℕ) : Injective (sobolevCircleL2 C P k) :=
  (toCircleL2_injective k).comp (sobolevFourierEquiv C P k).injective

theorem sobolevCircleL2_mem_range_iff (k : ℕ) (u : CircleL2) :
    u ∈ range (sobolevCircleL2 C P k) ↔ Summable (fun n ↦ weight k n*‖fourierCoeff u n‖^2) := by
  have hr : range (sobolevCircleL2 C P k)=range (toCircleL2 k) := by
    change range (toCircleL2 k ∘ sobolevFourierEquiv C P k)=_
    rw [range_comp,(sobolevFourierEquiv C P k).surjective.range_eq,image_univ]
  rw [hr,mem_range_toCircleL2_iff]

def sobolevContinuousRepresentative {k : ℕ} (hk : 0 < k) :
    C.SobolevSpace P k →L[ℂ] C(AddCircle (2*Real.pi),ℂ) :=
  (continuousDerivative hk).comp (sobolevFourierEquiv C P k).toContinuousLinearMap

theorem sobolevContinuousRepresentative_injective {k : ℕ} (hk : 0 < k) :
    Injective (sobolevContinuousRepresentative C P hk) :=
  (continuousRepresentative_injective hk).comp (sobolevFourierEquiv C P k).injective

theorem sobolevContinuousRepresentative_toLp {k : ℕ} (hk : 0 < k) (u : C.SobolevSpace P k) :
    ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ
      (sobolevContinuousRepresentative C P hk u)=sobolevCircleL2 C P k u :=
  continuousRepresentative_toLp hk (sobolevFourierEquiv C P k u)

theorem sobolevContinuousRepresentative_smooth {k : ℕ} (hk : 0 < k) (f : smoothCircle) :
    sobolevContinuousRepresentative C P hk (C.sobolevInclusion P k (smoothFamily C f))=f.val := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 2*Real.pi))
  rw [sobolevContinuousRepresentative_toLp,sobolevCircleL2_inclusion]

theorem sobolev_theta_contDiff {k l : ℕ} (hlk : l < k) (u : C.SobolevSpace P k) :
    ContDiff ℝ l (fun t : ℝ ↦ sobolevContinuousRepresentative C P (lt_of_le_of_lt (Nat.zero_le l) hlk) u
      (t : AddCircle (2*Real.pi))) := thetaRepresentative_contDiff hlk (sobolevFourierEquiv C P k u)

end ANNS.CircleStandard
