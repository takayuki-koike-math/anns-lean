module

public import ANNS.ChapterI.ManifoldChainStokes
public import ANNS.ChapterI.TopologicalDualCohomology

/-! # I.8.41: periods on the actual de Rham quotient

For positive degrees the quotient is ker(d)/im(d), with the already
constructed topology on smooth manifold forms. Integration on an actual
smooth cycle is a continuous functional on this quotient. Closed forms
also give equal integrals on chains whose difference is a boundary.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.ManifoldDeRham
open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {p : ℕ}
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instManifoldDeRhamPeriodsGroup :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldDeRhamPeriodsComplex :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldDeRhamPeriodsReal :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldDeRhamPeriodsFiber :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

theorem consecutive_d_zero (p : ℕ) :
    (smoothDCLM (p := p+1) A).comp (smoothDCLM (p := p) A)=0 := smoothDCLM_square A

/-- Degree p+1, keeping the incoming degree explicit to avoid truncated subtraction. -/
abbrev PositiveCohomology (p : ℕ) := TopologicalCohomology.Cohomology
  (smoothDCLM (p := p) A) (smoothDCLM (p := p+1) A) (consecutive_d_zero A p)

theorem cycle_annihilates_exact (s : NearSimplex E M (p+1) →₀ ℂ) (hs : chainBoundary s=0)
    (η : SmoothForms (m := p) A) : chainCurrent A s (smoothDCLM A η)=0 := by
  rw [chain_stokes,hs,map_zero]
  rfl

def period (s : NearSimplex E M (p+1) →₀ ℂ) (hs : chainBoundary s=0) :
    StrongDual ℂ (PositiveCohomology A p) :=
  TopologicalCohomology.pairing (smoothDCLM (p := p) A) (smoothDCLM (p := p+1) A)
    (consecutive_d_zero A p) ⟨chainCurrent A s,by
      apply ContinuousLinearMap.ext
      intro η
      exact cycle_annihilates_exact A s hs η⟩

theorem period_apply (s : NearSimplex E M (p+1) →₀ ℂ) (hs : chainBoundary s=0)
    (η : (smoothDCLM (p := p+1) A).ker) :
    period A s hs (Submodule.Quotient.mk η)=chainCurrent A s η.val := rfl

theorem exact_change (s : NearSimplex E M (p+1) →₀ ℂ) (hs : chainBoundary s=0)
    (η θ : SmoothForms (m := p+1) A) (f : SmoothForms (m := p) A)
    (he : η-θ=smoothDCLM A f) : chainCurrent A s η=chainCurrent A s θ := by
  apply sub_eq_zero.mp
  rw [← map_sub,he,cycle_annihilates_exact A s hs]

theorem boundary_annihilates_closed (b : NearSimplex E M (p+1) →₀ ℂ)
    (η : SmoothForms (m := p) A) (hη : smoothDCLM A η=0) :
    chainCurrent A (chainBoundary b) η=0 := by
  rw [← chain_stokes,hη,map_zero]

theorem homologous_chain_integral (s t : NearSimplex E M p →₀ ℂ)
    (b : NearSimplex E M (p+1) →₀ ℂ) (hb : s-t=chainBoundary b)
    (η : SmoothForms (m := p) A) (hη : smoothDCLM A η=0) :
    chainCurrent A s η=chainCurrent A t η := by
  apply sub_eq_zero.mp
  calc
    _=chainCurrent A (s-t) η :=
      (congrArg (fun T : StrongDual ℂ (SmoothForms (m := p) A) ↦ T η)
        ((chainCurrent (m := p) A).map_sub s t)).symm
    _=0 := by rw [hb,boundary_annihilates_closed A b η hη]

def periodZero (s : NearSimplex E M 0 →₀ ℂ) : StrongDual ℂ (smoothDCLM (p := 0) A).ker :=
  (chainCurrent A s).comp (smoothDCLM (p := 0) A).ker.subtypeL

theorem periodZero_apply (s : NearSimplex E M 0 →₀ ℂ) (η : (smoothDCLM (p := 0) A).ker) :
    periodZero A s η=chainCurrent A s η.val := rfl

end ANNS.ManifoldDeRham
