module

public import ANNS.ChapterI.StandardCubeIntegral
public import ANNS.ChapterI.CubeCoefficientCohomology

/-! # The cube isomorphism sends integration currents to their coefficients

The standard-coordinate Bochner integral annihilates exterior derivatives.
The normalized test form has integral equal to its coefficient, and the
proved quotient isomorphism sends the resulting constant current to exactly
that continuous coefficient functional.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactCube
open ExteriorDerivative CompactFormPullback

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]

def coordinateTests (n p : ℕ) : Tests (Fin n → ℝ) F p (standardDomain n) ≃L[ℂ]
    Tests (Model n) F p (domain n) :=
  continuousEquiv (domain n) (standardDomain n) (coordinateEquiv n).toHomeomorph
    (coordinateEquiv n).contDiff (fun x ↦ (coordinates_mem n x).symm) (coordinateEquiv n).symm.contDiff

theorem standardIntegralCLM_d (n : ℕ) (η : Tests (Fin (n+1) → ℝ) F n (standardDomain (n+1))) :
    standardIntegralCLM F (n+1) (testD (Fin (n+1) → ℝ) F n (standardDomain (n+1)) η)=0 := by
  have h := continuousEquiv_d (domain (n+1)) (standardDomain (n+1))
    (coordinateEquiv (n+1)).toHomeomorph (coordinateEquiv (n+1)).contDiff
    (fun x ↦ (coordinates_mem (n+1) x).symm) (coordinateEquiv (n+1)).symm.contDiff η
  exact (congrArg (Coefficients.integralCLM F (n+1)) h).trans (Coefficients.integralCLM_d F n _)

def standardTopTest (n : ℕ) (z : F) : Tests (Fin n → ℝ) F n (standardDomain n) :=
  (coordinateTests F n n).symm (topTest F n z)

theorem standardIntegral_topTest (n : ℕ) (z : F) : standardIntegralCLM F n (standardTopTest F n z)=z := by
  change Coefficients.integralCLM F n (coordinateTests F n n ((coordinateTests F n n).symm (topTest F n z)))=z
  rw [ContinuousLinearEquiv.apply_symm_apply,Coefficients.integralCLM_topTest]

theorem standardConstantCurrent_mem_cycles (n : ℕ) (ℓ : StrongDual ℂ F) :
    standardConstantCurrent F n ℓ ∈ EuclideanCurrents.cycles (F := F) (standardDomain n) n := by
  cases n with
  | zero => trivial
  | succ n =>
    apply ContinuousLinearMap.ext
    intro η
    change ℓ (standardIntegralCLM F (n+1) (testD (Fin (n+1) → ℝ) F n (standardDomain (n+1)) η))=0
    rw [standardIntegralCLM_d,map_zero]

def standardConstantClass (n : ℕ) (ℓ : StrongDual ℂ F) :
    EuclideanCurrents.Cohomology (F := F) (standardDomain n) n :=
  EuclideanCurrents.classOf (standardDomain n) n
    ⟨standardConstantCurrent F n ℓ,standardConstantCurrent_mem_cycles F n ℓ⟩

theorem standardCubeTopEquiv_constant (n : ℕ) (ℓ : StrongDual ℂ F) :
    Coefficients.standardCubeTopEquiv F n (standardConstantClass F n ℓ)=ℓ := by
  apply ContinuousLinearMap.ext
  intro z
  change ℓ (Coefficients.integralCLM F n (coordinateTests F n n
    ((coordinateTests F n n).symm (Coefficients.topTestCLM F n z))))=ℓ z
  rw [ContinuousLinearEquiv.apply_symm_apply,Coefficients.topTestCLM_apply,Coefficients.integralCLM_topTest]

theorem standardConstantClass_bijective (n : ℕ) : Function.Bijective (standardConstantClass F n) := by
  have hi := (Coefficients.standardCubeTopEquiv F n).injective
  constructor
  · intro a b h
    have h' := congrArg (Coefficients.standardCubeTopEquiv F n) h
    simpa only [standardCubeTopEquiv_constant] using h'
  · intro c
    refine ⟨Coefficients.standardCubeTopEquiv F n c,hi ?_⟩
    exact standardCubeTopEquiv_constant F n _

end ANNS.CompactCube
