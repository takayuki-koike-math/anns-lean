module

public import ANNS.ChapterI.CircleFormExterior
public import ANNS.ChapterI.CirclePeriodicPeriods
public import ANNS.ChapterI.ManifoldDeRhamPeriods
public import ANNS.ChapterI.CohomologySingleFunctional

/-! # The actual first de Rham cohomology of the circle

The quotient is the existing native `ker d / im d` of smooth manifold forms.
The isomorphism to the complex numbers is induced by the unnormalized angular
period integral. No finite-dimensionality or de Rham comparison is assumed.
This supplies the circle computation in Appendix, Mini-Exercise I.8.48(iii);
the homotopy transfer to the punctured plane is a separate step.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.CircleForms
open CircleSobolev CircleStandard ManifoldSimplexCurrents ManifoldExteriorDerivative
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (A : Centers)

def formPeriod : SmoothForms (m := 1) A →ₗ[ℂ] ℂ := periodLM.comp (oneCoefficient A)

theorem formPeriod_integral (η : SmoothForms (m := 1) A) :
    formPeriod A η=∫ t in (0 : ℝ)..2*Real.pi,
      scalarForm A η (t : AddCircle (2*Real.pi)) (fun _ ↦ angularVector (t : AddCircle (2*Real.pi))) :=
  periodLM_integral (oneCoefficient A η)

theorem exists_formPrimitive_iff (η : SmoothForms (m := 1) A) :
    (∃ θ : SmoothForms (m := 0) A,smoothD A θ=η) ↔ formPeriod A η=0 := by
  change (∃ θ : SmoothForms (m := 0) A,smoothD A θ=η) ↔ periodLM (oneCoefficient A η)=0
  rw [periodLM_integral,← exists_primitive_iff_period_zero]
  constructor
  · rintro ⟨θ,rfl⟩
    exact ⟨zeroCoefficient A θ,(coefficient_d A θ).symm⟩
  · rintro ⟨g,hg⟩
    refine ⟨zeroForm A g,?_⟩
    rw [d_zeroForm,hg,oneForm_oneCoefficient]

theorem formPeriod_surjective : Surjective (formPeriod A) := by
  intro c
  obtain ⟨f,hf⟩ := average_surjective (c/(2*Real.pi : ℂ))
  refine ⟨oneForm A f,?_⟩
  change periodLM (oneCoefficient A (oneForm A f))=c
  rw [oneCoefficient_oneForm]
  change (2*Real.pi : ℂ)*averageLM f=c
  rw [hf]
  have hp : (2*Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hp]

abbrev closedOneForms := (smoothDCLM (p := 0+1) A).ker

def closedFormPeriod : closedOneForms A →ₗ[ℂ] ℂ :=
  (formPeriod A).comp (closedOneForms A).subtype

abbrev circleBoundary := TopologicalCohomology.boundary
  (smoothDCLM (p := 0) A) (smoothDCLM (p := 0+1) A) (ManifoldDeRham.consecutive_d_zero A 0)

theorem circleBoundary_range : (circleBoundary A).range=(closedFormPeriod A).ker := by
  ext η
  change (∃ θ : SmoothForms (m := 0) A,circleBoundary A θ=η) ↔ formPeriod A η.val=0
  rw [← exists_formPrimitive_iff]
  constructor
  · rintro ⟨θ,hθ⟩
    exact ⟨θ,congrArg Subtype.val hθ⟩
  · rintro ⟨θ,hθ⟩
    exact ⟨θ,Subtype.ext hθ⟩

theorem closedFormPeriod_surjective : Surjective (closedFormPeriod A) := by
  intro c
  obtain ⟨η,hη⟩ := formPeriod_surjective A c
  exact ⟨⟨η,oneForm_closed A η⟩,hη⟩

def firstDeRhamEquiv : ManifoldDeRham.PositiveCohomology A 0 ≃ₗ[ℂ] ℂ :=
  TopologicalCohomology.singleFunctionalEquiv
    (smoothDCLM (p := 0) A) (smoothDCLM (p := 0+1) A) (ManifoldDeRham.consecutive_d_zero A 0)
    (closedFormPeriod A) (circleBoundary_range A) (closedFormPeriod_surjective A)

theorem firstDeRhamEquiv_mk (η : closedOneForms A) :
    firstDeRhamEquiv A (Submodule.Quotient.mk η)=formPeriod A η.val := rfl

theorem firstDeRham_finrank : Module.finrank ℂ (ManifoldDeRham.PositiveCohomology A 0)=1 := by
  rw [(firstDeRhamEquiv A).finrank_eq]
  exact Module.finrank_self ℂ

end ANNS.CircleForms
