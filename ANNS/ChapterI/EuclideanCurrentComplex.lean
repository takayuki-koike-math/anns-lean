module

public import ANNS.ChapterI.ContinuousDualComplexMaps
public import ANNS.ChapterI.CubeCurrentCohomology

/-! # Actual LF-current cohomology on arbitrary Euclidean open domains

The common transpose complex is instantiated with the actual continuous
exterior derivative. Its cube instance agrees definitionally with the
previous kernel/range quotient, retaining every already proved computation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open TopologicalSpace

namespace ANNS.EuclideanCurrents
open ExteriorDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : Opens E)

abbrev Current (p : ℕ) := StrongDual ℂ (Tests E F p U)

def differential (p : ℕ) : Current (F := F) U (p+1) →L[ℂ] Current (F := F) U p :=
  ContinuousDualComplex.differential (fun p ↦ testD E F p U) p

abbrev cycles (p : ℕ) := ContinuousDualComplex.cycles (fun p ↦ testD E F p U) p

abbrev boundary (p : ℕ) := ContinuousDualComplex.boundary (fun p ↦ testD E F p U)
  (fun p ↦ testD_comp_testD E F p U) p

abbrev Cohomology (p : ℕ) := ContinuousDualComplex.Cohomology (fun p ↦ testD E F p U)
  (fun p ↦ testD_comp_testD E F p U) p

def classOf (p : ℕ) : cycles (F := F) U p →ₗ[ℂ] Cohomology (F := F) U p :=
  ContinuousDualComplex.classOf _ _ p

def cubeEquiv (n p : ℕ) : Cohomology (F := F) (CompactCube.domain n) p ≃ₗ[ℂ]
    CompactCube.CurrentCohomology F n p := LinearEquiv.refl ℂ _

variable [CompleteSpace F]

theorem cube_off_top (n p : ℕ) (hp : p ≠ n) :
    Subsingleton (Cohomology (F := F) (CompactCube.domain n) p) := by
  let : Subsingleton (CompactCube.CurrentCohomology F n p) := CompactCube.currentCohomology_off_top F n p hp
  exact ⟨fun a b ↦ (cubeEquiv (F := F) n p).injective (Subsingleton.elim _ _)⟩

def cubeTopEquiv (n : ℕ) : Cohomology (F := ℂ) (CompactCube.domain n) n ≃ₗ[ℂ] ℂ :=
  (cubeEquiv (F := ℂ) n n).trans (CompactCube.topCurrentCohomologyEquiv n)

end ANNS.EuclideanCurrents
