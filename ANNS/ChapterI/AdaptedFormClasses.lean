module

public import ANNS.ChapterI.AdaptedFormLinear
public import ANNS.ChapterI.FormClasses

/-! # I.8.19: an injective map from actual locally L1 form classes to currents -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.AdaptedCenters

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*}
    [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : AdaptedCenters (E := E) (Fin r → ℂ) B)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Module.Basis (ι ⊕ κ) ℝ E)

local instance instAdaptedFormClassesLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormClassesLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormClassesLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormClassesLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B κ x) := fun _ ↦ inferInstance

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (O : OrientedAtlasIntegral.OrientedCover A.chart)

def formClassCurrent (K : CompactExhaustion M) :
    A.coefficientCover.FormClasses ι μ →ₗ[ℂ] StrongDual ℂ ((A.formCover κ).TestSpace K) :=
  (A.coefficientCover.aeZeroForms ι μ).liftQ (A.formCurrentLinear b μ O K) (by
    intro α hα
    change A.formCurrentLinear b μ O K α=0
    rw [← map_zero (A.formCurrentLinear b μ O K)]
    apply (A.formCurrentLinear_eq_iff_ae b μ O K α 0).mpr
    intro j
    filter_upwards [hα j] with y hy
    exact hy.trans (A.coefficientCover.formCoordinate_zero ι j y).symm)

theorem formClassCurrent_mk (K : CompactExhaustion M) (α : A.coefficientCover.integrableForms ι μ) :
    A.formClassCurrent b μ O K (A.coefficientCover.formClassMk ι μ α)=
      A.formCurrent b α.val μ α.property O K := rfl

theorem formClassCurrent_injective (K : CompactExhaustion M) :
    Injective (A.formClassCurrent b μ O K) := by
  intro α β
  induction α using Submodule.Quotient.induction_on with | H α =>
  induction β using Submodule.Quotient.induction_on with | H β =>
  intro h
  exact (A.coefficientCover.formClassMk_eq_iff ι μ α β).mpr
    ((A.formCurrentLinear_eq_iff_ae b μ O K α β).mp h)

end ANNS.SmoothBundle.AdaptedCenters
