module

public import ANNS.ChapterI.EuclideanCurrentComplex
public import ANNS.ChapterI.CompactPullbackContinuity
public import ANNS.ChapterI.CubeStandardCoordinates

/-! # LF-current cohomology under actual smooth ambient diffeomorphisms

The equivalence is induced by continuous derivative pullbacks, followed by
their actual strong-dual transposes. The standard finite-coordinate cube is
included, with no abstract cohomology-invariance input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff

namespace ANNS.EuclideanCurrents
open ExteriorDerivative CompactFormPullback

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (U : Opens E) (W : Opens V) (e : E ≃ₜ V)
    (he : ContDiff ℝ ∞ (e : E → V)) (hm : ∀ x,e x ∈ W ↔ x ∈ U)
    (hi : ContDiff ℝ ∞ (e.symm : V → E))

def diffeomorphismEquiv (p : ℕ) : Cohomology (F := F) U p ≃ₗ[ℂ] Cohomology (F := F) W p :=
  ContinuousDualComplex.cohomologyEquiv
    (fun p ↦ testD V F p W) (fun p ↦ testD E F p U)
    (fun p ↦ testD_comp_testD V F p W) (fun p ↦ testD_comp_testD E F p U)
    (fun _ ↦ pullbackCLM U W e he hm) (fun _ η ↦ pullback_d U W e he hm η)
    (fun _ ↦ pullbackCLM W U e.symm hi (inverse_membership U W e hm))
    (fun _ η ↦ pullback_d W U e.symm hi (inverse_membership U W e hm) η)
    (fun _ η ↦ pullback_inverse W U e.symm hi (inverse_membership U W e hm) he hm η)
    (fun _ η ↦ pullback_inverse U W e he hm hi (inverse_membership U W e hm) η) p

def standardCubeEquiv (n p : ℕ) : Cohomology (F := F) (CompactCube.domain n) p ≃ₗ[ℂ]
    Cohomology (F := F) (CompactCube.standardDomain n) p :=
  diffeomorphismEquiv (CompactCube.domain n) (CompactCube.standardDomain n)
    (CompactCube.coordinateEquiv n).toHomeomorph (CompactCube.coordinateEquiv n).contDiff
    (fun x ↦ (CompactCube.coordinates_mem n x).symm) (CompactCube.coordinateEquiv n).symm.contDiff p

theorem standardCube_off_top (n p : ℕ) (hp : p ≠ n) :
    Subsingleton (Cohomology (F := F) (CompactCube.standardDomain n) p) := by
  let : Subsingleton (Cohomology (F := F) (CompactCube.domain n) p) := cube_off_top n p hp
  exact ⟨fun a b ↦ (standardCubeEquiv (F := F) n p).symm.injective (Subsingleton.elim _ _)⟩

def standardCubeTopEquiv (n : ℕ) : Cohomology (F := ℂ) (CompactCube.standardDomain n) n ≃ₗ[ℂ] ℂ :=
  (standardCubeEquiv (F := ℂ) n n).symm.trans (cubeTopEquiv n)

end ANNS.EuclideanCurrents
