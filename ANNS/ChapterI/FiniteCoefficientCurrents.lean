module

public import ANNS.ChapterI.GeometricCurrentSigns

/-! # Finite-rank constant coefficient currents on the standard cube

Coordinates of a continuous functional on C^r are its values on the
standard basis. This gives the stated C^r top test-degree class, including
rank zero, for the actual signed LF-current quotient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Function
open scoped BigOperators

namespace ANNS.FiniteCoefficientCurrents

def dualCoordinates (r : ℕ) : StrongDual ℂ (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) where
  toFun ℓ i := ℓ (Pi.single i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def functional (r : ℕ) (z : Fin r → ℂ) : StrongDual ℂ (Fin r → ℂ) :=
  ∑ i,z i • ContinuousLinearMap.proj i

theorem functional_apply (r : ℕ) (z v : Fin r → ℂ) :
    functional r z v=∑ i,z i*v i := by
  simp [functional]

theorem dualCoordinates_functional (r : ℕ) (z : Fin r → ℂ) : dualCoordinates r (functional r z)=z := by
  funext i
  change functional r z (Pi.single i 1)=z i
  rw [functional_apply]
  simp [Pi.single_apply]

theorem functional_dualCoordinates (r : ℕ) (ℓ : StrongDual ℂ (Fin r → ℂ)) :
    functional r (dualCoordinates r ℓ)=ℓ := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : ∑ i : Fin r,v i • Pi.single i (1 : ℂ)=v := by
    funext j
    simp [Pi.smul_apply,Pi.single_apply]
  have h := congrArg ℓ hv
  rw [map_sum] at h
  simp only [map_smul] at h
  rw [functional_apply]
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

def dualEquiv (r : ℕ) : StrongDual ℂ (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ) :=
  { dualCoordinates r with
    invFun := functional r
    left_inv := functional_dualCoordinates r
    right_inv := dualCoordinates_functional r }

def cubeTopEquiv (n r : ℕ) :
    EuclideanCurrents.Cohomology (F := Fin r → ℂ) (CompactCube.standardDomain n) n ≃ₗ[ℂ] (Fin r → ℂ) :=
  (CompactCube.Coefficients.standardCubeTopEquiv (Fin r → ℂ) n).trans (dualEquiv r)

def signedCubeTopEquiv (n r : ℕ) :
    EuclideanCurrents.SignedCohomology (F := Fin r → ℂ) (CompactCube.standardDomain n) n n ≃ₗ[ℂ]
      (Fin r → ℂ) :=
  (EuclideanCurrents.signedStandardCubeTopEquiv (F := Fin r → ℂ) n).trans (dualEquiv r)

theorem signedCube_positiveCurrentDegree (n r p q : ℕ) (h : n=p+q) (hq : 0 < q) :
    Subsingleton (EuclideanCurrents.SignedCohomology (F := Fin r → ℂ) (CompactCube.standardDomain n) n p) :=
  EuclideanCurrents.signedStandardCube_off_top n p (by omega)

end ANNS.FiniteCoefficientCurrents
