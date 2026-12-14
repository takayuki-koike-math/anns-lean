module

public import ANNS.ChapterI.ManifoldPeriodHausdorff
public import ANNS.ChapterI.SmoothSingularCurrentPeriods

/-! # General-manifold compact-current duality with no next-degree input

Hausdorffness is now a theorem from actual periods. The original signed
current evaluation pairing is consequently bijective in every degree,
also on noncompact manifolds. Its value on integration currents remains
the original period functional.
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

namespace ANNS.ManifoldCompactCurrent
open ManifoldSimplexCurrents ManifoldExteriorDerivative ManifoldDeRham

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance generalCurrentModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance generalCurrentModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance generalCurrentModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance generalCurrentFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance
local instance generalCurrentCyclesGroup (p : ℕ) : AddCommGroup (smoothDCLM (p := p) A).ker := (smoothDCLM (p := p) A).ker.addCommGroup
local instance generalCurrentCyclesModule (p : ℕ) : Module ℂ (smoothDCLM (p := p) A).ker := (smoothDCLM (p := p) A).ker.module

def generalDualityEquiv (p q : ℕ) : Cohomology A p q ≃ₗ[ℂ] StrongDual ℂ (PositiveCohomology A p) := by
  let : T2Space (PositiveCohomology A (p+1)) := positive_cohomology_t2 A (p+1)
  exact dualityEquiv A p q

theorem generalDualityEquiv_apply (p q : ℕ) (T : Cohomology A p q) :
    generalDualityEquiv A p q T=pairing A p q T := rfl

def generalZeroDualityEquiv (q : ℕ) : ZeroCohomology A q ≃ₗ[ℂ] StrongDual ℂ (smoothDCLM (p := 0) A).ker := by
  let : T2Space (PositiveCohomology A 0) := positive_cohomology_t2 A 0
  exact zeroDualityEquiv A q

theorem generalZeroDualityEquiv_apply (q : ℕ) (T : ZeroCohomology A q) :
    generalZeroDualityEquiv A q T=zeroPairing A q T := rfl

def generalIntegerPositiveDuality (n p : ℕ) :
    IntegerCohomology A n ((n : ℤ)-(p+1 : ℕ)) ≃ₗ[ℂ] StrongDual ℂ (PositiveCohomology A p) := by
  let : T2Space (PositiveCohomology A (p+1)) := positive_cohomology_t2 A (p+1)
  exact integerPositiveDuality A n p

def generalIntegerZeroDuality (n : ℕ) :
    IntegerCohomology A n n ≃ₗ[ℂ] StrongDual ℂ (smoothDCLM (p := 0) A).ker := by
  let : T2Space (PositiveCohomology A 0) := positive_cohomology_t2 A 0
  exact integerZeroDuality A n

theorem generalIntegerPositiveDuality_integration (n p : ℕ)
    (s : SmoothSingular.Chain E M (p+1)) (hs : SmoothSingular.boundary s=0) :
    generalIntegerPositiveDuality A n p (SmoothSingular.integerIntegrationClass A n p s hs)=
      SmoothSingular.period A p s hs := by
  let : T2Space (PositiveCohomology A (p+1)) := positive_cohomology_t2 A (p+1)
  exact SmoothSingular.integerDuality_integrationClass A n p s hs

theorem generalIntegerZeroDuality_integration (n : ℕ) (s : SmoothSingular.Chain E M 0) :
    generalIntegerZeroDuality A n (SmoothSingular.integerZeroIntegrationClass A n s)=
      SmoothSingular.zeroPeriod A s := by
  let : T2Space (PositiveCohomology A 0) := positive_cohomology_t2 A 0
  exact SmoothSingular.integerZeroDuality_integrationClass A n s

end ANNS.ManifoldCompactCurrent
