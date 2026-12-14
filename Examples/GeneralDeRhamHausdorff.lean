module

import ANNS.ChapterI.ManifoldGeneralCurrentDuality

/-! Actual periods close the exact-form range and remove duality assumptions. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle ANNS
open scoped ContDiff Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance
local instance (p : ℕ) : AddCommGroup (ManifoldExteriorDerivative.smoothDCLM (p := p) A).ker :=
  (ManifoldExteriorDerivative.smoothDCLM (p := p) A).ker.addCommGroup
local instance (p : ℕ) : Module ℂ (ManifoldExteriorDerivative.smoothDCLM (p := p) A).ker :=
  (ManifoldExteriorDerivative.smoothDCLM (p := p) A).ker.module

example (p : ℕ) : T2Space (ManifoldDeRham.PositiveCohomology A p) :=
  ManifoldDeRham.positive_cohomology_t2 A p

example (p : ℕ) : IsClosed (ManifoldDeRham.boundaries A p : Set (ManifoldDeRham.cycles A p)) :=
  ManifoldDeRham.boundaries_isClosed A p

example (p q : ℕ) : ManifoldCompactCurrent.Cohomology A p q ≃ₗ[ℂ]
    StrongDual ℂ (ManifoldDeRham.PositiveCohomology A p) :=
  ManifoldCompactCurrent.generalDualityEquiv A p q

example (n p : ℕ) : ManifoldCompactCurrent.IntegerCohomology A n ((n : ℤ)-(p+1 : ℕ)) ≃ₗ[ℂ]
    StrongDual ℂ (ManifoldDeRham.PositiveCohomology A p) :=
  ManifoldCompactCurrent.generalIntegerPositiveDuality A n p
