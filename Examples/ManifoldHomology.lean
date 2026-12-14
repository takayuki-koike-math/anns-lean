module

import ANNS.ChapterI.ManifoldHomologyPeriods

/-! Integration uses actual smooth chains, actual manifold forms and both
kernel/image quotients. No Stokes or square-zero identity is a premise. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle Set
open scoped ContDiff Manifold
open ANNS.ManifoldSimplexCurrents ANNS.ManifoldDeRham ANNS.ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : ANNS.SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {p : ℕ}

local instance : NormedAddCommGroup (ANNS.DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance : NormedSpace ℂ (ANNS.DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance : NormedSpace ℝ (ANNS.DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance : ∀ x,AddCommGroup (ANNS.DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

example (s : NearSimplex E M (p+2) →₀ ℂ) : chainBoundary (chainBoundary s)=0 :=
  chainBoundary_square s

example (s : positiveCycles (E := E) (M := M) p) (η : (smoothDCLM (p := p+1) A).ker) :
    homologyPeriod A p (Submodule.Quotient.mk s) (Submodule.Quotient.mk η)=
      chainCurrent A s.val η.val := homologyPeriod_apply A p s η

example (b : NearSimplex E M (p+2) →₀ ℂ) (η : (smoothDCLM (p := p+1) A).ker) :
    homologyPeriod A p (Submodule.Quotient.mk (positiveBoundary (E := E) (M := M) p b))
      (Submodule.Quotient.mk η)=0 := by
  rw [homologyPeriod_apply]
  exact boundary_annihilates_closed A b η.val η.property

example (s : NearSimplex E M 0 →₀ ℂ) (η : (smoothDCLM (p := 0) A).ker) :
    homologyPeriodZero A (Submodule.Quotient.mk s) η=chainCurrent A s η.val :=
  homologyPeriodZero_apply A s η
