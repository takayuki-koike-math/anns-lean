module

import ANNS.ChapterI.ManifoldHomotopyContinuity
import ANNS.ChapterI.ManifoldSmoothContraction
import ANNS.ChapterI.ManifoldCylinderCohomology

/-! Downstream use of the actual primitive and cylinder comparison.
These tests keep the base manifold abstract and therefore exercise the
native tangent-form API without reducing it to a Euclidean model. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Bundle ANNS
open scoped ContDiff Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (H : ManifoldHomotopy.Data (E := E) (M := M) (V := E) (N := M))
    (a : M) (h0 : (fun x ↦ H.map (0,x))=fun _ ↦ a) (h1 : (fun x ↦ H.map (1,x))=id)

example {p : ℕ} (η : ManifoldSimplexCurrents.SmoothForms (m := p+1) A)
    (hη : ManifoldExteriorDerivative.smoothD A η=0) :
    ∃ θ : ManifoldSimplexCurrents.SmoothForms (m := p) A,
      ManifoldExteriorDerivative.smoothD A θ=η :=
  ⟨ManifoldHomotopy.operatorCLM A A H η,
    ManifoldHomotopy.contraction_primitive A H a h0 h1 η hη⟩

example {p : ℕ} : Continuous (ManifoldHomotopy.operatorCLM (p := p) A A H) :=
  (ManifoldHomotopy.operatorCLM A A H).continuous

example (D : SmoothBundle.AdaptedCenters (E := ℝ × E) (Fin 1 → ℂ)
    (Trivial (ManifoldCylinder.Cylinder M) (Fin 1 → ℂ))) (p : ℕ)
    (z : ManifoldDeRham.Cohomology A p) :
    (ManifoldCylinder.cohomologyEquiv A D p).symm (ManifoldCylinder.cohomologyEquiv A D p z)=z :=
  LinearEquiv.symm_apply_apply _ z
