module

public import ANNS.ChapterI.CircleScalarSmoothRange
public import ANNS.ChapterI.FrechetContinuousLift

/-! # Green operators on the native Fréchet space of circle sections

The L² residual lifts continuously to smooth sections for arbitrary L² input.
The Green operator lifts continuously for smooth input. Both lifts are tied
to the actual L² operators through the injective native inclusion.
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

variable (C : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := 1) (LineBundle (2*Real.pi)))
    (m : ℕ) (a : Fin (m+2) → smoothCircle) (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0)

theorem residual_mem_familyL2_range (u : CircleL2) :
    circleScalarResidual m a ha u ∈ (familyL2 C).toLinearMap.range := by
  obtain ⟨k,hk,_⟩ := circleScalarResidual_smooth m a ha u
  exact ⟨smoothFamily C k,(familyL2_smoothFamily C k).trans hk⟩

def familyResidualLM : CircleL2 →ₗ[ℂ] C.compatible :=
  LinearLift.lift (familyL2 C).toLinearMap (familyL2_injective C)
    (circleScalarResidual m a ha).toLinearMap (residual_mem_familyL2_range C m a ha)

theorem familyResidualLM_spec (u : CircleL2) :
    familyL2 C (familyResidualLM C m a ha u)=circleScalarResidual m a ha u :=
  LinearLift.lift_spec _ _ _ _ u

theorem familyResidualLM_continuous : Continuous (familyResidualLM C m a ha) := by
  apply FrechetClosedGraph.continuous_of_injective_comp
    ((familyResidualLM C m a ha).restrictScalars ℝ) ((familyL2 C).restrictScalars ℝ)
    (familyL2_injective C)
  have he : (familyL2 C) ∘ (familyResidualLM C m a ha)=circleScalarResidual m a ha := by
    funext u
    exact familyResidualLM_spec C m a ha u
  change Continuous ((familyL2 C) ∘ (familyResidualLM C m a ha))
  rw [he]
  exact (circleScalarResidual m a ha).continuous

def familyResidual : CircleL2 →L[ℂ] C.compatible :=
  ⟨familyResidualLM C m a ha,familyResidualLM_continuous C m a ha⟩

theorem familyResidual_spec (u : CircleL2) :
    familyL2 C (familyResidual C m a ha u)=circleScalarResidual m a ha u :=
  familyResidualLM_spec C m a ha u

theorem green_mem_familyL2_range (s : C.compatible) :
    circleScalarGreen m a ha (familyL2 C s) ∈ (familyL2 C).toLinearMap.range := by
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv C).surjective s
  simp only [smoothFamilyEquiv_apply,familyL2_smoothFamily]
  obtain ⟨g,hg⟩ := circleScalarGreen_smooth m a ha f
  exact ⟨smoothFamily C g,(familyL2_smoothFamily C g).trans hg⟩

def familyGreenLM : C.compatible →ₗ[ℂ] C.compatible :=
  LinearLift.lift (familyL2 C).toLinearMap (familyL2_injective C)
    ((circleScalarGreen m a ha).comp (familyL2 C)).toLinearMap (green_mem_familyL2_range C m a ha)

theorem familyGreenLM_spec (s : C.compatible) :
    familyL2 C (familyGreenLM C m a ha s)=circleScalarGreen m a ha (familyL2 C s) :=
  LinearLift.lift_spec _ _ _ _ s

theorem familyGreenLM_continuous : Continuous (familyGreenLM C m a ha) := by
  apply FrechetClosedGraph.continuous_of_injective_comp
    ((familyGreenLM C m a ha).restrictScalars ℝ) ((familyL2 C).restrictScalars ℝ)
    (familyL2_injective C)
  have he : (familyL2 C) ∘ (familyGreenLM C m a ha)=
      (circleScalarGreen m a ha) ∘ (familyL2 C) := by
    funext s
    exact familyGreenLM_spec C m a ha s
  change Continuous ((familyL2 C) ∘ (familyGreenLM C m a ha))
  rw [he]
  exact (circleScalarGreen m a ha).continuous.comp (familyL2 C).continuous

def familyGreen : C.compatible →L[ℂ] C.compatible :=
  ⟨familyGreenLM C m a ha,familyGreenLM_continuous C m a ha⟩

theorem familyGreen_spec (s : C.compatible) :
    familyL2 C (familyGreen C m a ha s)=circleScalarGreen m a ha (familyL2 C s) :=
  familyGreenLM_spec C m a ha s

theorem familyScalar_weak (k : ℕ) (b : Fin (k+1) → smoothCircle) (s : C.compatible) :
    HasWeakScalarEquation k b (familyL2 C s) (familyL2 C (familyScalar C k b s)) := by
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv C).surjective s
  simp only [smoothFamilyEquiv_apply,familyScalar_smoothFamily,familyL2_smoothFamily]
  exact fun t ↦ scalarFormalAdjoint_pairing k b t f

theorem familyGreen_correct (s : C.compatible) :
    familyScalar C (m+1) a (familyGreen C m a ha s)=s-familyResidual C m a ha (familyL2 C s) := by
  apply familyL2_injective C
  rw [map_sub,familyResidual_spec]
  have h := familyScalar_weak C (m+1) a (familyGreen C m a ha s)
  rw [familyGreen_spec] at h
  exact weakScalar_unique (m+1) a h
    ((weakScalar_iff_graph (m+1) a ha _ _).mpr (circleScalarGreen_solution m a ha (familyL2 C s)))

theorem familyGreen_complement (s : C.compatible) :
    familyL2 C (familyGreen C m a ha s) ∈ (circleScalarOperator (m+1) a).kerᗮ := by
  rw [familyGreen_spec]
  exact circleScalarGreen_complement m a ha (familyL2 C s)

theorem familyResidual_kernel (u : CircleL2) :
    familyScalar C (m+1) (scalarFormalAdjointCoefficients (m+1) a) (familyResidual C m a ha u)=0 := by
  obtain ⟨k,hk,hk0⟩ := circleScalarResidual_smooth m a ha u
  have he : familyResidual C m a ha u=smoothFamily C k := by
    apply familyL2_injective C
    rw [familyResidual_spec,familyL2_smoothFamily]
    exact hk.symm
  rw [he,familyScalar_smoothFamily,← scalarFormalAdjointTest_formula,hk0]
  exact (smoothFamilyEquiv C).map_zero

end ANNS.CircleStandard
