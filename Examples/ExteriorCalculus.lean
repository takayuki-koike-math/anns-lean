module

import ANNS.ChapterI.ManifoldExteriorCoverChanges
import ANNS.ChapterI.ConnectionTestOperators
import ANNS.ChapterI.DualConnectionMatrices
import ANNS.ChapterI.BoxBoundaryCurrents
import ANNS.ChapterI.SmoothExteriorDerivative

/-! Downstream use of the actual differentials, a smooth connection matrix and
the higher-dimensional box Stokes identity. These are proof examples, not inputs. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Bundle TopologicalSpace
open scoped ContDiff Manifold

example (η : ANNS.ExteriorDerivative.Tests (Fin 2 → ℝ) ℂ 0 ⊤) :
    ANNS.ExteriorDerivative.testD (Fin 2 → ℝ) ℂ 1 ⊤
      (ANNS.ExteriorDerivative.testD (Fin 2 → ℝ) ℂ 0 ⊤ η)=0 :=
  ANNS.ExteriorDerivative.testD_square _ _ _ _ η

example (a b : Fin 3 → ℝ) (hab : a ≤ b) :
    ANNS.ExteriorDerivative.currentD (Fin 3 → ℝ) ℂ 2 0 ⊤
      (ANNS.BoxFormStokes.boxCurrent 2 a b)=-ANNS.BoxFormStokes.boundaryCurrent 2 a b :=
  ANNS.BoxFormStokes.current_stokes 2 a b hab

example (A : (Fin 2 → ℝ) → ANNS.ConnectionForms.OneForm (Fin 2 → ℝ) ℂ)
    (hA : ContDiff ℝ ∞ A) (η : ANNS.ExteriorDerivative.Tests (Fin 2 → ℝ) ℂ 1 ⊤) :
    tsupport (ANNS.ConnectionForms.testConnection (Fin 2 → ℝ) ℂ 1 ⊤ A hA η) ⊆ tsupport η :=
  ANNS.ConnectionForms.testConnection_support _ _ _ _ _ _ η

example (η : ANNS.ExteriorDerivative.SmoothForms (Fin 3 → ℝ) ℂ 1) :
    ANNS.ExteriorDerivative.smoothD (Fin 3 → ℝ) ℂ 2
      (ANNS.ExteriorDerivative.smoothD (Fin 3 → ℝ) ℂ 1 η)=0 :=
  ANNS.ExteriorDerivative.smoothD_square _ _ _ η

example (A : ANNS.ConnectionForms.OneForm (Fin 2 → ℝ) ℂ)
    (v : Fin 2 → ℝ) (ℓ : ℂ →L[ℂ] ℂ) (u : ℂ) :
    ℓ (A v u)+ANNS.ConnectionForms.dualOneForm (Fin 2 → ℝ) ℂ A v ℓ u=0 :=
  ANNS.ConnectionForms.dual_pairing_cancellation _ _ A v ℓ u

section Manifold
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] (p : ℕ)
    (A D : ANNS.SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance exteriorExampleModelGroup :
    NormedAddCommGroup (ANNS.DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance exteriorExampleModelComplex :
    NormedSpace ℂ (ANNS.DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance exteriorExampleModelReal :
    NormedSpace ℝ (ANNS.DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance exteriorExampleFiberGroup :
    ∀ x, AddCommGroup (ANNS.DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

example (f : ANNS.ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    ANNS.ManifoldExteriorDerivative.smoothD A (ANNS.ManifoldExteriorDerivative.smoothD A f)=0 :=
  ANNS.ManifoldExteriorDerivative.smoothD_square A f

example (f : ANNS.ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    (A.formCover (Fin (p+1))).changeCover (D.formCover (Fin (p+1)))
      (ANNS.ManifoldExteriorDerivative.smoothDCLM A f)=
        ANNS.ManifoldExteriorDerivative.smoothDCLM D
          ((A.formCover (Fin p)).changeCover (D.formCover (Fin p)) f) :=
  ANNS.ManifoldExteriorDerivative.smoothD_changeCover A D f

example [T2Space M] (K : CompactExhaustion M)
    (f : (A.formCover (Fin p)).TestSpace K) :
    ANNS.ManifoldExteriorDerivative.testDCLM A K
      (ANNS.ManifoldExteriorDerivative.testDCLM A K f)=0 :=
  ANNS.ManifoldExteriorDerivative.testD_square A K f

end Manifold
