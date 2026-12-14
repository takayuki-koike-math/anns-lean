module

import ANNS.ChapterI.BundleDualConnection
import ANNS.ChapterI.NearSimplexCoordinateStokes
import ANNS.ChapterI.ConnectionIntegrationByParts

/-! Downstream examples for ordinary bundle connection data, compact tests,
dual transposes, and simplex coordinate-flux integration. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle Set MeasureTheory
open scoped ContDiff Manifold

example (σ : ANNS.SmoothSimplexCurrents.NearSimplex (Fin 4 → ℝ) 3)
    (η : (Fin 4 → ℝ) → (Fin 4 → ℝ) [⋀^Fin 2]→L[ℝ] ℂ) (hη : ContDiff ℝ ∞ η) :
    (∫ x in ANNS.SimplexCurrents.simplex 3,extDeriv η (σ.map x)
      (fun i ↦ fderiv ℝ σ.map x (Pi.single i 1)))=
        ANNS.SimplexFormStokes.coordinateBoundary 2 (ANNS.FormPullback.pullback σ.map η) :=
  ANNS.SmoothSimplexCurrents.stokes_coordinate_global σ η hη

example (A : (Fin 2 → ℝ) → ANNS.ConnectionForms.OneForm (Fin 2 → ℝ) (Fin 3 → ℂ))
    (f : (Fin 2 → ℝ) → (Fin 3 → ℂ)) (ℓ : (Fin 2 → ℝ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (hf : ContDiff ℝ ∞ f) (hℓ : ContDiff ℝ ∞ ℓ) :
    (∫ x in ANNS.SimplexCurrents.simplex 2,
      ANNS.ConnectionForms.covariantDerivative _ _
        (fun y ↦ ANNS.ConnectionForms.dualOneForm _ _ (A y)) ℓ x (Pi.single 0 1) (f x)+
      ℓ x (ANNS.ConnectionForms.covariantDerivative _ _ A f x (Pi.single 0 1)))=
    ∫ y in ANNS.SimplexCurrents.simplex 1,
      ℓ ((0 : Fin 2).insertNth (ANNS.SimplexCurrents.height 1 y) y)
        (f ((0 : Fin 2).insertNth (ANNS.SimplexCurrents.height 1 y) y))-
      ℓ ((0 : Fin 2).insertNth 0 y) (f ((0 : Fin 2).insertNth 0 y)) :=
  ANNS.ConnectionForms.integral_pairing_covariantDerivative 1 0 A f ℓ isOpen_univ
    hf.contDiffOn hℓ.contDiffOn (subset_univ _)

section GeneralBundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : ANNS.SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p : ℕ}
    (Γ : ANNS.BundleConnection.PrimalAtlas A)

local instance exampleConnectionModelGroup :
    NormedAddCommGroup (ANNS.DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance exampleConnectionModelComplex :
    NormedSpace ℂ (ANNS.DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance exampleConnectionModelReal :
    NormedSpace ℝ (ANNS.DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance exampleConnectionFiberGroup :
    ∀ x,AddCommGroup (ANNS.DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

example : Continuous (ANNS.BundleConnection.smoothDCLM (p := p) A
    (ANNS.BundleConnection.dualAtlas A Γ)) :=
  (ANNS.BundleConnection.smoothDCLM A (ANNS.BundleConnection.dualAtlas A Γ)).continuous

example [T2Space M] (K L : CompactExhaustion M)
    (f : (A.formCover (Fin p)).TestSpace K) :
    (A.formCover (Fin (p+1))).changeExhaustion K L
      (ANNS.BundleConnection.testDCLM A (ANNS.BundleConnection.dualAtlas A Γ) K f)=
        ANNS.BundleConnection.testDCLM A (ANNS.BundleConnection.dualAtlas A Γ) L
          ((A.formCover (Fin p)).changeExhaustion K L f) :=
  ANNS.BundleConnection.testD_changeExhaustion A (ANNS.BundleConnection.dualAtlas A Γ) K L f

example [T2Space M] (K : CompactExhaustion M) (q : ℕ)
    (T : StrongDual ℂ ((A.formCover (Fin (p+1))).TestSpace K))
    (f : (A.formCover (Fin p)).TestSpace K) :
    ANNS.BundleConnection.currentConnection A Γ K q T f=
      (-1 : ℂ)^(q+1)*T (ANNS.BundleConnection.testDCLM A (ANNS.BundleConnection.dualAtlas A Γ) K f) :=
  ANNS.BundleConnection.currentConnection_apply A Γ K q T f

end GeneralBundle
