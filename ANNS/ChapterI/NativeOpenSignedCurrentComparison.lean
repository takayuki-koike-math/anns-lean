module

public import ANNS.ChapterI.NativeOpenSignedCurrentComplex
public import ANNS.ChapterI.NativeOpenGeometricCurrents
public import ANNS.ChapterI.NativeOpenCurrentConnecting

/-! # Signed native Mayer-Vietoris uses the existing integer current complex

The comparison is an equality of the actual complexes, induced by the
identical currents and the proved transpose-scalar identity. Its homology
agrees with both the existing kernel/image quotient and integer geometric
degree. No compatibility or quasi-isomorphism is assumed.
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

local instance signedCompareModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedCompareModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedCompareModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedCompareFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance


local instance signedCompareAdd (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedCompareModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedCompareTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedCompareSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance signedCompareConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance

theorem d_eq_scaled (U : Opens M) (p : ℕ) (T : Current A U (p+1)) :
    d A Γ n U p T=ContinuousDualComplex.differential
      (ContinuousDualComplex.scaledTest (openTestD A Γ U) (CurrentSigns.sign n)) p T :=
  (ContinuousDualComplex.scaled_differential (openTestD A Γ U) (CurrentSigns.sign n) p T).symm

theorem complex_eq_signed (U : Opens M) : complex A Γ hΓ n U=
    ContinuousDualComplex.signedComplex (openTestD A Γ U) (openTestD_comp A Γ hΓ U) n := by
  unfold complex ContinuousDualComplex.signedComplex ContinuousDualComplex.complex
  congr 1
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact d_eq_scaled A Γ n U p

def unsignedHomologyEquiv (U : Opens M) (p : ℕ) :
    (complex A Γ hΓ n U).homology p ≃ₗ[ℂ] NativeOpenCurrents.Cohomology A Γ hΓ U p :=
  (HomologicalComplex.homologyMapIso (eqToIso (complex_eq_signed A Γ hΓ n U)) p).toLinearEquiv.trans
    ((ContinuousDualComplex.homologyEquiv
      (ContinuousDualComplex.scaledTest (openTestD A Γ U) (CurrentSigns.sign n))
      (ContinuousDualComplex.scaledTest_square (openTestD A Γ U) (openTestD_comp A Γ hΓ U)
        (CurrentSigns.sign n)) p).trans
      (ContinuousDualComplex.scaledCohomologyEquiv (openTestD A Γ U) (openTestD_comp A Γ hΓ U)
        (CurrentSigns.sign n) (CurrentSigns.sign_ne_zero n) p))

def geometricHomologyEquivAt (U : Opens M) (p : ℕ) (q : ℤ) (h : (n : ℤ)-p=q) :
    (complex A Γ hΓ n U).homology p ≃ₗ[ℂ]
      NativeOpenCurrents.GeometricCohomology A Γ hΓ U n q :=
  (unsignedHomologyEquiv A Γ hΓ n U p).trans
    (NativeOpenCurrents.geometricUnsignedEquivAt A Γ hΓ U n p q h).symm

def geometricComplex (U : Opens M) : CochainComplex (ModuleCat ℂ) ℤ :=
  (complex A Γ hΓ n U).extend (ComplexShape.embeddingUpIntLE n)

theorem geometricComplex_eq (U : Opens M) :
    geometricComplex A Γ hΓ n U=NativeOpenCurrents.geometricComplex A Γ hΓ U n := by
  unfold geometricComplex
  rw [complex_eq_signed]
  rfl

theorem cycles_eq_unsigned (U : Opens M) (p : ℕ) :
    cycles A Γ n U p=NativeOpenCurrents.cycles A Γ U p := by
  cases p with
  | zero => rfl
  | succ p =>
    ext T
    change CurrentSigns.sign n p • NativeOpenCurrents.d A Γ U p T=0 ↔
      NativeOpenCurrents.d A Γ U p T=0
    constructor
    · intro h
      apply ContinuousLinearMap.ext
      intro η
      have he := congrArg (fun L : Current A U p ↦ L η) h
      change CurrentSigns.sign n p*NativeOpenCurrents.d A Γ U p T η=0 at he
      exact (mul_eq_zero.mp he).resolve_left (CurrentSigns.sign_ne_zero n p)
    · intro h
      rw [h]
      apply ContinuousLinearMap.ext
      intro η
      change CurrentSigns.sign n p*0=0
      exact mul_zero _

end ANNS.NativeOpenSignedCurrents
