module

public import ANNS.ChapterI.CubeCurrentCohomology
public import ANNS.ChapterI.FrechetEvaluationCriteria

/-! # Continuous cube integration and Thom representatives with coefficients

Both maps use the actual compactly supported forms and the actual interval
operators. The coefficient space may be any complete complex normed space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactCube.Coefficients
open CompactCylinder ExteriorDerivative

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]

def pointSupport : Compacts (Model 0) := ⟨univ,isCompact_univ⟩

def pointSupported : F →ₗ[ℂ]
    SmoothVectorSupported.Space (F := Model 0 [⋀^Fin 0]→L[ℝ] F) pointSupport where
  toFun z := ⟨fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Model 0) (Fin 0) z,
    contDiff_const,fun _ hx ↦ False.elim (hx (mem_univ _))⟩
  map_add' _ _ := by apply ContDiffMapSupportedIn.ext; intro x; ext v; rfl
  map_smul' _ _ := by apply ContDiffMapSupportedIn.ext; intro x; ext v; rfl

theorem pointSupported_continuous : Continuous (pointSupported F) := by
  refine SmoothVectorSupported.continuous_fromFrechet (X := F) pointSupport (pointSupported F) ?_
  intro x
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Model 0) F (Fin 0)).continuous

def pointTest : F →L[ℂ] Tests (Model 0) F 0 (domain 0) :=
  (TestFunction.ofSupportedInCLM ℂ (show (pointSupport : Set (Model 0)) ⊆ domain 0 from subset_univ _)).comp
    ⟨pointSupported F,pointSupported_continuous F⟩

def topTestCLM : (n : ℕ) → F →L[ℂ] Tests (Model n) F n (domain n)
  | 0 => pointTest F
  | n+1 => (thomCLM (domain n) unitKernel).comp (topTestCLM n)

theorem topTestCLM_apply : ∀ (n : ℕ) (z : F),topTestCLM F n z=topTest F n z
  | 0,_ => rfl
  | n+1,z => by
    change thom (domain n) unitKernel (topTestCLM F n z)=thom (domain n) unitKernel (topTest F n z)
    rw [topTestCLM_apply]

def pointIntegral : Tests (Model 0) F 0 (domain 0) →L[ℂ] F where
  toFun η := η 0 Fin.elim0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousAlternatingMap.uniformContinuous_eval_const Fin.elim0).continuous.comp
    (show Continuous (fun η : Tests (Model 0) F 0 (domain 0) ↦ η 0) from continuous_eval_const 0)

def integralCLM : (n : ℕ) → Tests (Model n) F n (domain n) →L[ℂ] F
  | 0 => pointIntegral F
  | n+1 => (integralCLM n).comp (integrateCLM (domain n))

theorem integralCLM_topTest : ∀ (n : ℕ) (z : F),integralCLM F n (topTest F n z)=z
  | 0,_ => rfl
  | n+1,z => by
    change integralCLM F n (integrate (domain n) (thom (domain n) unitKernel (topTest F n z)))=z
    rw [integrate_thom (domain n) unitKernel unitKernel_mass,integralCLM_topTest]

theorem integralCLM_d : ∀ (n : ℕ) (η : Tests (Model (n+1)) F n (domain (n+1))),
    integralCLM F (n+1) (testD (Model (n+1)) F n (domain (n+1)) η)=0
  | 0,η => by
    change pointIntegral F (integrate (domain 0) (testD (ℝ × Model 0) F 0 (cylinder (domain 0)) η))=0
    rw [integrate_d_zero,map_zero]
  | n+1,η => by
    change integralCLM F (n+1)
      (integrate (domain (n+1)) (testD (ℝ × Model (n+1)) F (n+1) (cylinder (domain (n+1))) η))=0
    rw [eq_neg_of_add_eq_zero_left (integrate_d_add_d_integrate (domain (n+1)) η),map_neg,
      integralCLM_d n,neg_zero]

def constantCurrent (n : ℕ) : StrongDual ℂ F →L[ℂ] Current F n n :=
  Distribution.extend (integralCLM F n)

def coefficient (n : ℕ) : Current F n n →L[ℂ] StrongDual ℂ F :=
  Distribution.extend (topTestCLM F n)

theorem coefficient_apply (n : ℕ) (T : Current F n n) (z : F) :
    coefficient F n T z=T (topTest F n z) := by
  change T (topTestCLM F n z)=T (topTest F n z)
  rw [topTestCLM_apply]

theorem coefficient_constant (n : ℕ) (ℓ : StrongDual ℂ F) :
    coefficient F n (constantCurrent F n ℓ)=ℓ := by
  apply ContinuousLinearMap.ext
  intro z
  rw [coefficient_apply]
  change ℓ (integralCLM F n (topTest F n z))=ℓ z
  rw [integralCLM_topTest]

theorem constantCurrent_closed (n : ℕ) (ℓ : StrongDual ℂ F) :
    CurrentClosed F n n (constantCurrent F n ℓ) := by
  cases n with
  | zero => trivial
  | succ n =>
    apply ContinuousLinearMap.ext
    intro η
    change ℓ (integralCLM F (n+1) (testD (Model (n+1)) F n (domain (n+1)) η))=0
    rw [integralCLM_d,map_zero]

end ANNS.CompactCube.Coefficients
