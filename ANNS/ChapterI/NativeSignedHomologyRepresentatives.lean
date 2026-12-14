module

public import ANNS.ChapterI.NativeOpenHomologyRepresentatives
public import ANNS.ChapterI.NativeOpenSignedCurrentComplex
public import ANNS.ChapterI.NativeOpenSignedCurrentComparison
public import ANNS.ChapterI.NativeOpenCurrentConnecting

/-! # Actual signed current classes agree with the existing quotient

The equality of the native signed complex with the scaled transpose
complex preserves the actual current, not only its abstract homology.
This includes test degree zero and all native nontrivial flat bundles.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenSignedCurrents
open BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : Atlas A) (hΓ : ParallelFrames A Γ) (n : ℕ)

local instance signedRepresentativeModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedRepresentativeModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedRepresentativeModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedRepresentativeFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance


local instance signedRepresentativeAdd (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedRepresentativeModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedRepresentativeTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedRepresentativeSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance signedRepresentativeConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance

def unsignedCyclesEquiv (U : Opens M) (p : ℕ) :
    cycles A Γ n U p ≃ₗ[ℂ] NativeOpenCurrents.cycles A Γ U p :=
  LinearEquiv.ofEq _ _ (cycles_eq_unsigned A Γ n U p)

theorem unsignedCyclesEquiv_val (U : Opens M) (p : ℕ) (a : cycles A Γ n U p) :
    (unsignedCyclesEquiv A Γ n U p a).val=a.val := rfl

def scaledCycle (U : Opens M) (p : ℕ) (a : cycles A Γ n U p) :
    ContinuousDualComplex.cycles
      (ContinuousDualComplex.scaledTest (openTestD A Γ U) (CurrentSigns.sign n)) p := by
  refine ⟨a.val,?_⟩
  cases p with
  | zero => trivial
  | succ p =>
    change ContinuousDualComplex.differential
      (ContinuousDualComplex.scaledTest (openTestD A Γ U) (CurrentSigns.sign n)) p a.val=0
    rw [← d_eq_scaled]
    exact a.property

theorem scaledCycle_val (U : Opens M) (p : ℕ) (a : cycles A Γ n U p) :
    (scaledCycle A Γ n U p a).val=a.val := rfl

theorem homologyTransport_homologyClass (U : Opens M) (p : ℕ) (a : cycles A Γ n U p) :
    (HomologicalComplex.homologyMapIso (eqToIso (complex_eq_signed A Γ hΓ n U)) p).toLinearEquiv
      (homologyClass A Γ hΓ n U p a)=
        ContinuousDualComplex.homologyClass
          (ContinuousDualComplex.scaledTest (openTestD A Γ U) (CurrentSigns.sign n))
          (ContinuousDualComplex.scaledTest_square (openTestD A Γ U) (openTestD_comp A Γ hΓ U)
            (CurrentSigns.sign n)) p (scaledCycle A Γ n U p a) := by
  exact ModuleHomologyRepresentatives.homologyMap_cyclesMk (complex A Γ hΓ n U)
    p ((ComplexShape.down ℕ).next p) rfl
    (ContinuousDualComplex.signedComplex (openTestD A Γ U) (openTestD_comp A Γ hΓ U) n)
    (eqToIso (complex_eq_signed A Γ hΓ n U)).hom a.val (cycle_next_zero A Γ hΓ n U p a)
    (scaledCycle A Γ n U p a).val
    (ContinuousDualComplex.cycle_next_zero
      (ContinuousDualComplex.scaledTest (openTestD A Γ U) (CurrentSigns.sign n))
      (ContinuousDualComplex.scaledTest_square (openTestD A Γ U) (openTestD_comp A Γ hΓ U)
        (CurrentSigns.sign n)) p (scaledCycle A Γ n U p a)) (by simp [scaledCycle_val]; rfl)

theorem unsignedHomologyEquiv_homologyClass (U : Opens M) (p : ℕ) (a : cycles A Γ n U p) :
    unsignedHomologyEquiv A Γ hΓ n U p (homologyClass A Γ hΓ n U p a)=
      ContinuousDualComplex.classOf (openTestD A Γ U) (openTestD_comp A Γ hΓ U) p
        (unsignedCyclesEquiv A Γ n U p a) := by
  change ContinuousDualComplex.scaledCohomologyEquiv (openTestD A Γ U) (openTestD_comp A Γ hΓ U)
      (CurrentSigns.sign n) (CurrentSigns.sign_ne_zero n) p
      (ContinuousDualComplex.homologyEquiv
        (ContinuousDualComplex.scaledTest (openTestD A Γ U) (CurrentSigns.sign n))
        (ContinuousDualComplex.scaledTest_square (openTestD A Γ U) (openTestD_comp A Γ hΓ U)
          (CurrentSigns.sign n)) p
        ((HomologicalComplex.homologyMapIso (eqToIso (complex_eq_signed A Γ hΓ n U)) p).toLinearEquiv
          (homologyClass A Γ hΓ n U p a)))=_
  rw [homologyTransport_homologyClass,ContinuousDualComplex.homologyEquiv_homologyClass,
    ContinuousDualComplex.scaledCohomologyEquiv_classOf]
  congr 1

theorem homologyClass_surjective (U : Opens M) (p : ℕ) :
    Function.Surjective (homologyClass A Γ hΓ n U p) := by
  intro x
  obtain ⟨a,ha⟩ := ContinuousDualComplex.classOf_surjective (openTestD A Γ U)
    (openTestD_comp A Γ hΓ U) p (unsignedHomologyEquiv A Γ hΓ n U p x)
  refine ⟨(unsignedCyclesEquiv A Γ n U p).symm a,(unsignedHomologyEquiv A Γ hΓ n U p).injective ?_⟩
  rw [unsignedHomologyEquiv_homologyClass,LinearEquiv.apply_symm_apply]
  exact ha

end ANNS.NativeOpenSignedCurrents
