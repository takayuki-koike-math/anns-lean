module

public import ANNS.ChapterI.SmoothSingularChainFunctionals
public import ANNS.ChapterI.CohomologyHausdorffRange

/-! # Closed exact forms and Hausdorff de Rham cohomology

The proved actual period theorem and universal coefficients identify
boundaries with the intersection of the kernels of continuous integer
cycle periods. Thus the original quotient topology is Hausdorff on
every manifold, without a finite-dimensionality or good-cover input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle
open scoped ContDiff Manifold

namespace ANNS.ManifoldDeRham
open SmoothSingular

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance periodHausdorffModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance periodHausdorffModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance periodHausdorffModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance periodHausdorffFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance

local instance periodHausdorffIntegerModule (p : ℕ) : Module ℤ (IntegerCycles (E := E) (M := M) p) :=
  ((SimplicialCochains.integerComplex (simplicial E M)).sc p).g.hom.ker.module

theorem mem_boundaries_iff_periods_zero (p : ℕ) (α : cycles A p) :
    α ∈ boundaries A p ↔ ∀ z : IntegerCycles (E := E) (M := M) p,cyclePeriod A p z α=0 := by
  rw [← Submodule.Quotient.mk_eq_zero]
  change classOf A p α=0 ↔ _
  constructor
  · intro h z
    rw [cyclePeriod_evaluation,h,map_zero,map_zero,LinearMap.zero_apply]
  · intro h
    apply (periodCohomology_bijective A p).1
    rw [map_zero]
    apply (SimplicialCochains.quotientEvaluationEquiv (simplicial E M) ℂ p).injective
    rw [map_zero]
    ext z
    obtain ⟨z,rfl⟩ := ((SimplicialCochains.integerComplex (simplicial E M)).sc p).moduleCatToCycles.range.mkQ_surjective z
    change SimplicialCochains.quotientEvaluationEquiv (simplicial E M) ℂ p
      (periodCohomology A p (classOf A p α)) (Submodule.Quotient.mk z)=0
    rw [← cyclePeriod_evaluation]
    exact h z

def allCyclePeriods (p : ℕ) : cycles A p →L[ℂ] (IntegerCycles (E := E) (M := M) p → ℂ) :=
  ContinuousLinearMap.pi (cyclePeriod A p)

theorem boundaries_eq_ker_periods (p : ℕ) : boundaries A p=(allCyclePeriods A p).ker := by
  ext α
  rw [mem_boundaries_iff_periods_zero]
  change (∀ z,cyclePeriod A p z α=0) ↔ allCyclePeriods A p α=0
  exact ⟨fun h ↦ funext h,fun h z ↦ congrFun h z⟩

theorem boundaries_isClosed (p : ℕ) : IsClosed (boundaries A p : Set (cycles A p)) := by
  rw [boundaries_eq_ker_periods]
  exact (allCyclePeriods A p).isClosed_ker

theorem positive_cohomology_t2 (p : ℕ) : T2Space (PositiveCohomology A p) := by
  let : IsClosed (boundaries A (p+1) : Set (cycles A (p+1))) := boundaries_isClosed A (p+1)
  change T2Space (cycles A (p+1) ⧸ boundaries A (p+1))
  infer_instance

theorem exteriorDerivative_range_closed (p : ℕ) :
    IsClosed ((ManifoldExteriorDerivative.smoothDCLM (p := p) A).range : Set (Space A (p+1))) := by
  let : T2Space (PositiveCohomology A p) := positive_cohomology_t2 A p
  exact TopologicalCohomology.range_closed_of_hausdorff _ _ (consecutive_d_zero A p)

end ANNS.ManifoldDeRham
