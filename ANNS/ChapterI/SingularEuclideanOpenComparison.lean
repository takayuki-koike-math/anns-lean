module

public import ANNS.ChapterI.SmallSingularOpenDomain
public import ANNS.ChapterI.SmallSingularDeRhamComparison
public import ANNS.ChapterI.CechDeRhamBalls

/-! # De Rham/ordinary singular comparison on every Euclidean open domain

The good cover by all contained balls, the partitions, primitives,
subdivision, and the ordinary-singular comparison are all constructed.
The empty domain and every nonnegative degree are included.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set TopologicalSpace

namespace ANNS.SmallSingular

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (W : Opens E)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem ballCover_covers_domain (x : E) (hx : x ∈ W) :
    ∃ i,x ∈ CechDeRham.ballCover W i := by
  have h : x ∈ CechDeRham.ambient (CechDeRham.ballCover W) := by
    rw [CechDeRham.ballCover_ambient]
    exact hx
  exact Opens.mem_iSup.mp h

def openDomainOrdinaryCechEquiv (n : ℕ) : AlgebraicTopology.SingularCohomology W F n ≃ₗ[ℂ]
    CechComplexCoefficients.Cohomology (fun i ↦ (CechDeRham.ballCover W i : Set E)) F n :=
  ordinaryDomainCechEquiv (W : Set E) (fun i ↦ (CechDeRham.ballCover W i : Set E))
    (fun i ↦ i.property.2) (fun i ↦ (CechDeRham.ballCover W i).isOpen)
    (ballCover_covers_domain W)
    (euclideanGoodCover (CechDeRham.ballCover W) (CechDeRham.ballCover_contractible W)) F n

def deRhamOrdinaryOpenEquiv (n : ℕ) : OpenDeRham.Cohomology (F := F) W n ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology W F n :=
  ((CechDeRham.openBallComparison (F := F) W n).trans
    (euclideanConstantCohomologyEquiv (F := F) (CechDeRham.ballCover W) n)).trans
      (openDomainOrdinaryCechEquiv (F := F) W n).symm

theorem deRhamOrdinaryOpenEquiv_via_cech (n : ℕ) (a : OpenDeRham.Cohomology (F := F) W n) :
    openDomainOrdinaryCechEquiv (F := F) W n (deRhamOrdinaryOpenEquiv (F := F) W n a)=
      euclideanConstantCohomologyEquiv (F := F) (CechDeRham.ballCover W) n
        (CechDeRham.openBallComparison (F := F) W n a) :=
  (openDomainOrdinaryCechEquiv (F := F) W n).apply_symm_apply _

end ANNS.SmallSingular
