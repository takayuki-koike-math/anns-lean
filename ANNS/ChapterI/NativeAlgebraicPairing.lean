module

public import ANNS.ChapterI.NativeAlgebraicIntegration

/-! # The comparison map on cohomology is precisely integration of a wedge product -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance algPairModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance algPairModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance algPairModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance algPairFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance algPairOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance algPairOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance algPairOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance algPairPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance algPairPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

def algebraicCohomologyMap (U : Opens M) (p : ℕ) : NativeOpenFlat.Cohomology c hc A U p →ₗ[ℂ]
    NonnegativeCohomology.Cohomology
      (ReverseTestDual.d n (NativeOpenCompact.d A (c.nativeConnection hc A) U))
      (ReverseTestDual.d_square n _ (NativeOpenCompact.d_square A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) U)) p :=
  NonnegativeCohomology.cohomologyMap (NativeOpenFlat.d c hc A U) (NativeOpenFlat.d_square c hc A U)
    _ _ (algebraicIntegration c hc A O K U) (algebraicIntegration_d c hc A O K U) p

def algebraicEvaluationEquiv (U : Opens M) (p q : ℕ) (h : p+q=n) :
    NonnegativeCohomology.Cohomology
      (ReverseTestDual.d n (NativeOpenCompact.d A (c.nativeConnection hc A) U))
      (ReverseTestDual.d_square n _ (NativeOpenCompact.d_square A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) U)) p ≃ₗ[ℂ]
      Module.Dual ℂ (NativeOpenCompact.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) U q) :=
  ReverseTestDual.evaluationEquiv n _ (NativeOpenCompact.d_square A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) U) p q h
    (NativeOpenCurrents.openTests_subsingleton A U (n+1) (by simp))

theorem algebraicEvaluation_map (U : Opens M) (p q : ℕ) (h : p+q=n)
    (x : NativeOpenFlat.Cohomology c hc A U p) :
    algebraicEvaluationEquiv c hc A U p q h (algebraicCohomologyMap c hc A O K U p x)=
      openPoincarePairing c hc A O K U p q h x := by
  refine Quotient.inductionOn x ?_
  intro α
  apply LinearMap.ext
  intro y
  refine Quotient.inductionOn y ?_
  intro η
  exact LinearMap.congr_fun (algebraicIntegration_atDegree c hc A O K U p q h α.val) η.val

theorem algebraicCohomologyMap_bijective_iff (U : Opens M) (p q : ℕ) (h : p+q=n) :
    Bijective (algebraicCohomologyMap c hc A O K U p) ↔
      Bijective (openPoincarePairing c hc A O K U p q h) := by
  let e := algebraicEvaluationEquiv c hc A U p q h
  constructor
  · intro H
    constructor
    · intro x y hxy
      apply H.1
      apply e.injective
      exact (algebraicEvaluation_map c hc A O K U p q h x).trans
        (hxy.trans (algebraicEvaluation_map c hc A O K U p q h y).symm)
    · intro y
      obtain ⟨x,hx⟩ := H.2 (e.symm y)
      refine ⟨x,?_⟩
      rw [← algebraicEvaluation_map,hx]
      exact e.apply_symm_apply y
  · intro H
    constructor
    · intro x y hxy
      apply H.1
      rw [← algebraicEvaluation_map c hc A O K U p q h x,
        ← algebraicEvaluation_map c hc A O K U p q h y,hxy]
    · intro y
      obtain ⟨x,hx⟩ := H.2 (e y)
      exact ⟨x,e.injective ((algebraicEvaluation_map c hc A O K U p q h x).trans hx)⟩

end ANNS.NativeFixedIntegration
