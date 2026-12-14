module

import ANNS.ChapterI.ManifoldSingularDegreeZero
import ANNS.ChapterI.ManifoldContractibleSingularComparison

/-! # Ordinary singular comparison in degree zero and for a smooth contraction -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Bundle ANNS ManifoldZeroCohomology
open scoped ContDiff Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

-- This applies to arbitrary disconnected and empty manifolds as well.
example : ManifoldDeRham.Cohomology A 0 ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M ℂ 0 := singularAllComponentsEquiv A

example (f : ManifoldDeRham.cycles A 0) (x : M) :
    letI := ChartedSpace.locallyPathConnectedSpace E M
    AlgebraicTopology.singularLocallyConstantEquiv M ℂ
      (singularAllComponentsEquiv A (ManifoldDeRham.classOf A 0 f)) x=value A f.val x :=
  singularAllComponentsEquiv_normalization A f x

-- The scalar action is induced from complex multiplication of the actual
-- ordinary singular cochains, with mathlib's continuous singular chains.
example (z : ℂ) (α : ManifoldDeRham.Cohomology A 0) :
    singularAllComponentsEquiv A (z • α)=z • singularAllComponentsEquiv A α :=
  (singularAllComponentsEquiv A).map_smul z α

-- The same actual scalar de Rham and ordinary singular quotients compare
-- in every degree when an actual smooth contraction is provided.
example (H : ManifoldHomotopy.Data (E := E) (M := M) (V := E) (N := M)) (a : M)
    (h0 : (fun x ↦ H.map (0,x))=fun _ ↦ a) (h1 : (fun x ↦ H.map (1,x))=id)
    (p : ℕ) : ManifoldDeRham.Cohomology A p ≃ₗ[ℂ]
      AlgebraicTopology.SingularCohomology M ℂ p :=
  ManifoldHomotopy.contractionSingularEquiv A H a h0 h1 p

-- A nonzero positive singular class obstructs an actual smooth contraction.
example (p : ℕ) (z : AlgebraicTopology.SingularCohomology M ℂ (p+1)) (hz : z ≠ 0) :
    ¬ ∃ (H : ManifoldHomotopy.Data (E := E) (M := M) (V := E) (N := M)) (a : M),
      (fun x ↦ H.map (0,x))=(fun _ ↦ a) ∧ (fun x ↦ H.map (1,x))=id := by
  rintro ⟨H,a,h0,h1⟩
  let : ContractibleSpace M := H.contractionContractibleSpace a h0 h1
  let : Subsingleton (AlgebraicTopology.SingularCohomology M ℂ (p+1)) :=
    AlgebraicTopology.singularCohomology_positive_of_contractible M ℂ (p+1) (Nat.succ_ne_zero p)
  exact hz (Subsingleton.elim _ _)
