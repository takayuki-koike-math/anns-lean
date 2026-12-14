module

public import ANNS.ChapterI.CircleDerivativeGreen
public import ANNS.ChapterI.CircleIntrinsicSobolevOperator

/-! # The circle smooth derivative range in the actual Frechet topology

The zero-mean condition is a continuous functional on the existing compatible
bundle-section space. It proves closedness of the actual periodic derivative
image for every positive order. The coefficient space's inherited C⁰ topology
is not substituted for the Frechet topology of the native section space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open Set Function Topology Bundle MeasureTheory
open scoped lp ContDiff Manifold Classical ComplexConjugate

namespace ANNS.CircleStandard
open CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (C : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := 1) (LineBundle (2*Real.pi)))

def familyContinuousLM : C.compatible →ₗ[ℂ] C(AddCircle (2*Real.pi),ℂ) :=
  smoothCircle.subtype.comp (smoothFamilyEquiv C).symm.toLinearMap

theorem familyContinuousLM_apply (s : C.compatible) (x : AddCircle (2*Real.pi)) :
    familyContinuousLM C s x=C.globalEvaluation x s 0 := rfl

theorem familyContinuous_continuous : Continuous (familyContinuousLM C) := by
  apply FrechetClosedGraph.continuous_of_graph_closed ((familyContinuousLM C).restrictScalars ℝ)
  have hc : IsClosed {z : C.compatible × C(AddCircle (2*Real.pi),ℂ) |
      ∀ x,z.2 x=C.globalEvaluation x z.1 0} := by
    simp_rw [ofPred_forall]
    refine isClosed_iInter fun x ↦ isClosed_eq ?_ ?_
    · exact ((ContinuousMap.evalCLM ℂ x).continuous.comp continuous_snd)
    · exact ((ContinuousLinearMap.proj (R := ℂ) 0).comp (C.globalEvaluation x)).continuous.comp continuous_fst
  convert hc using 1
  ext z
  change (z.2=familyContinuousLM C z.1) ↔ ∀ x,z.2 x=C.globalEvaluation x z.1 0
  exact ContinuousMap.ext_iff

def familyContinuous : C.compatible →L[ℂ] C(AddCircle (2*Real.pi),ℂ) :=
  ⟨familyContinuousLM C,familyContinuous_continuous C⟩

def familyL2 : C.compatible →L[ℂ] CircleL2 :=
  (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ).comp (familyContinuous C)

theorem familyL2_smoothFamily (f : smoothCircle) :
    familyL2 C (smoothFamily C f)=zeroFourierEquiv (smoothFourierLM 0 f) := by
  rw [zeroFourierEquiv_smooth]
  change ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ
    ((smoothFamilyEquiv C).symm (smoothFamilyEquiv C f)).val=_
  rw [LinearEquiv.symm_apply_apply]

def familyAverage : C.compatible →L[ℂ] ℂ := circleAverage.comp (familyL2 C)

theorem familyAverage_smoothFamily (f : smoothCircle) :
    familyAverage C (smoothFamily C f)=averageLM f := by
  change circleAverage (familyL2 C (smoothFamily C f))=averageLM f
  rw [familyL2_smoothFamily,zeroFourierEquiv_smooth,circleAverage_smooth,averageLM_fourier]

def familyDerivative (m : ℕ) : C.compatible →ₗ[ℂ] C.compatible :=
  (smoothFamilyEquiv C).toLinearMap.comp ((smoothDerivativeLM m).comp (smoothFamilyEquiv C).symm.toLinearMap)

theorem familyDerivative_smoothFamily (m : ℕ) (f : smoothCircle) :
    familyDerivative C m (smoothFamily C f)=smoothFamily C (smoothDerivative m f) := by
  change smoothFamilyEquiv C (smoothDerivativeLM m ((smoothFamilyEquiv C).symm (smoothFamilyEquiv C f)))=_
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem familyDerivative_range {m : ℕ} (hm : 0 < m) :
    (familyDerivative C m).range=(familyAverage C).ker := by
  ext s
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv C).surjective s
  change (∃ t : C.compatible,familyDerivative C m t=smoothFamily C f) ↔
    familyAverage C (smoothFamily C f)=0
  rw [familyAverage_smoothFamily,← show f ∈ (smoothDerivativeLM m).range ↔ averageLM f=0 from
    (show f ∈ (smoothDerivativeLM m).range ↔ f ∈ averageLM.ker from
      Iff.of_eq (congrArg (fun S : Submodule ℂ smoothCircle ↦ f ∈ S) (smoothDerivative_range_eq_average_kernel hm)))]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨g,rfl⟩ := (smoothFamilyEquiv C).surjective s
    refine ⟨g,?_⟩
    apply (smoothFamilyEquiv C).injective
    exact (familyDerivative_smoothFamily C m g).symm.trans hs
  · rintro ⟨g,hg⟩
    exact ⟨smoothFamily C g,(familyDerivative_smoothFamily C m g).trans (congrArg (smoothFamily C) hg)⟩

theorem familyDerivative_range_closed {m : ℕ} (hm : 0 < m) :
    IsClosed ((familyDerivative C m).range : Set C.compatible) := by
  rw [familyDerivative_range C hm]
  exact (familyAverage C).isClosed_ker

theorem familyDerivative_range_iff_l2 (m : ℕ) (s : C.compatible) :
    s ∈ (familyDerivative C m).range ↔ familyL2 C s ∈ (circleDerivative m).toFun.range := by
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv C).surjective s
  change smoothFamily C f ∈ _ ↔ familyL2 C (smoothFamily C f) ∈ _
  rw [familyL2_smoothFamily,zeroFourierEquiv_smooth,← smoothDerivative_range_iff_circleRange]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨g,rfl⟩ := (smoothFamilyEquiv C).surjective s
    refine ⟨g,?_⟩
    apply (smoothFamilyEquiv C).injective
    exact (familyDerivative_smoothFamily C m g).symm.trans hs
  · rintro ⟨g,hg⟩
    exact ⟨smoothFamily C g,(familyDerivative_smoothFamily C m g).trans (congrArg (smoothFamily C) hg)⟩

end ANNS.CircleStandard
