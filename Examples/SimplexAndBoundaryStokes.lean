module

import ANNS.ChapterI.ManifoldChainStokes
import ANNS.ChapterI.ManifoldLocalStokes
import ANNS.ChapterI.ExteriorPairingIntegration

/-! Downstream uses of the oriented simplex, finite-chain and boundary-chart
theorems. Both factors in the coefficient pairing may have positive degree. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle Set MeasureTheory
open scoped ContDiff Manifold

section GeneralManifold
open ANNS.ManifoldSimplexCurrents

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : ANNS.SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {p : ℕ}

local instance exampleBoundaryModelGroup :
    NormedAddCommGroup (ANNS.DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance exampleBoundaryModelComplex :
    NormedSpace ℂ (ANNS.DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance exampleBoundaryModelReal :
    NormedSpace ℝ (ANNS.DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance exampleBoundaryFiberGroup :
    ∀ x,AddCommGroup (ANNS.DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

example (σ : NearSimplex E M (p+1)) (q : ℕ) :
    ANNS.ManifoldExteriorDerivative.compactCurrentD A q (current A σ)=
      ((-1 : ℂ)^(q+1)) • chainCurrent A (simplexBoundary σ) := by
  rw [chainCurrent_simplexBoundary]
  exact current_stokes A σ q

example (s : NearSimplex E M (p+1) →₀ ℂ) (q : ℕ) (hs : chainBoundary s=0) :
    ANNS.ManifoldExteriorDerivative.compactCurrentD A q (chainCurrent A s)=0 :=
  cycleCurrent_closed A s q hs

example (s : NearSimplex E M (p+2) →₀ ℂ) (q : ℕ) :
    ANNS.ManifoldExteriorDerivative.compactCurrentD A q (chainCurrent A (chainBoundary s))=0 :=
  chainBoundaryCurrent_closed A s q

example (σ : (Fin (p+1) → ℝ) → M)
    (hσ : ContMDiff 𝓘(ℝ,Fin (p+1) → ℝ) 𝓘(ℝ,E) ∞ σ)
    (η : ANNS.ManifoldExteriorDerivative.Section (E := E) (M := M) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (ANNS.ManifoldExteriorDerivative.coordinate (A.chart j) η)
      (A.chart j).target)
    (hK : HasCompactSupport (ANNS.ManifoldExteriorDerivative.pullback σ η)) :
    (∫ x in ANNS.BoxFormStokes.halfSpace (0 : Fin (p+1)),
      ANNS.ManifoldExteriorDerivative.pullback σ (ANNS.ManifoldExteriorDerivative.d A η) x
        (ANNS.BoxFormStokes.frame p))=
      ((-1 : ℤ)^(0+1)) • ∫ y : Fin p → ℝ,
        ANNS.ManifoldExteriorDerivative.pullback
          (σ ∘ (0 : Fin (p+1)).insertNth (α := fun _ ↦ ℝ) 0) η y (fun j ↦ Pi.single j 1) :=
  ANNS.ManifoldExteriorDerivative.halfSpace_pullback_stokes A σ hσ η hη 0 hK

end GeneralManifold

section PositiveDegrees
open ANNS.ExteriorPairing

example (A : (Fin 3 → ℝ) → ANNS.ConnectionForms.OneForm (Fin 3 → ℝ) (Fin 2 → ℂ))
    (α : (Fin 3 → ℝ) → Form (Fin 3 → ℝ) (Fin 2 → ℂ) (Fin 1))
    (β : (Fin 3 → ℝ) → Form (Fin 3 → ℝ) ((Fin 2 → ℂ) →L[ℂ] ℂ) (Fin 1))
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (v : Fin 1 ⊕ Fin 1 → (Fin 3 → ℝ)) :
    (∫ x in ANNS.SimplexCurrents.simplex 3,
      coefficient v (covariantCoefficientDerivative A α x (Pi.single 0 1)) (β x)+
        coefficient v (α x) (covariantCoefficientDerivative
          (fun y ↦ ANNS.ConnectionForms.dualOneForm _ _ (A y)) β x (Pi.single 0 1)))=
      ∫ y in ANNS.SimplexCurrents.simplex 2,
        coefficient v (α ((0 : Fin 3).insertNth (ANNS.SimplexCurrents.height 2 y) y))
          (β ((0 : Fin 3).insertNth (ANNS.SimplexCurrents.height 2 y) y))-
        coefficient v (α ((0 : Fin 3).insertNth 0 y)) (β ((0 : Fin 3).insertNth 0 y)) :=
  integral_covariantCoefficient 2 0 v A α β isOpen_univ hα.contDiffOn hβ.contDiffOn (subset_univ _)

end PositiveDegrees
