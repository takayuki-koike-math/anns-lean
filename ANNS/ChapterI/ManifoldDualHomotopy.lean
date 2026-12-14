module

public import ANNS.ChapterI.ManifoldHomotopyContinuity
public import ANNS.ChapterI.ManifoldCohomologyHomotopy
public import ANNS.ChapterI.DistributionExtension

/-! # The actual manifold homotopy transposes to the strong-dual complexes

Continuity of H has been proved before transposition. Currents are indexed
here by test-form degree, so the displayed differential is the unsigned
transpose. The original degree signs can then be inserted explicitly.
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

namespace ANNS.ManifoldHomotopy
open ManifoldExteriorDerivative ManifoldSimplexCurrents

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (H : Data (E := E) (M := M) (V := V) (N := N)) {p : ℕ}

def dualOperator : StrongDual ℂ (SmoothForms (m := p) D) →L[ℂ]
    StrongDual ℂ (SmoothForms (m := p+1) A) := Distribution.extend (operatorCLM A D H)

theorem dualOperator_apply (T : StrongDual ℂ (SmoothForms (m := p) D))
    (η : SmoothForms (m := p+1) A) : dualOperator A D H T η=T (operator A D H η) := rfl

theorem dual_homotopy_zero (T : StrongDual ℂ (SmoothForms (m := 0) D)) :
    Distribution.extend (smoothDCLM (p := 0) A) (dualOperator A D H T)=
      Distribution.extend (atTime A D H 1 right_mem_uIcc) T-
        Distribution.extend (atTime A D H 0 left_mem_uIcc) T := by
  apply ContinuousLinearMap.ext
  intro η
  change T (operator A D H (smoothD A η))=
    T (atTime A D H 1 right_mem_uIcc η)-T (atTime A D H 0 left_mem_uIcc η)
  rw [homotopy_zero,map_sub]

theorem dual_homotopy_formula (T : StrongDual ℂ (SmoothForms (m := p+1) D)) :
    Distribution.extend (smoothDCLM (p := p+1) A) (dualOperator A D H T)+
      dualOperator A D H (Distribution.extend (smoothDCLM (p := p) D) T)=
        Distribution.extend (atTime A D H 1 right_mem_uIcc) T-
          Distribution.extend (atTime A D H 0 left_mem_uIcc) T := by
  apply ContinuousLinearMap.ext
  intro η
  change T (operator A D H (smoothD A η))+T (smoothD D (operator A D H η))=
    T (atTime A D H 1 right_mem_uIcc η)-T (atTime A D H 0 left_mem_uIcc η)
  rw [← map_add,homotopy_formula,map_sub]

theorem dual_closed_homotopy (T : StrongDual ℂ (SmoothForms (m := p+1) D))
    (hT : Distribution.extend (smoothDCLM (p := p) D) T=0) :
    Distribution.extend (smoothDCLM (p := p+1) A) (dualOperator A D H T)=
      Distribution.extend (atTime A D H 1 right_mem_uIcc) T-
        Distribution.extend (atTime A D H 0 left_mem_uIcc) T := by
  have he := dual_homotopy_formula A D H T
  rw [hT,map_zero,add_zero] at he
  exact he

end ANNS.ManifoldHomotopy
