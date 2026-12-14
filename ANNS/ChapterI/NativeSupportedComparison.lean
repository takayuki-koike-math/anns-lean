module

public import ANNS.ChapterI.NativeDualFirstPairing
public import ANNS.ChapterI.FlatCocycleCurrentDuality

/-! # I.8.53. Compactly supported integration with coefficients in the dual flat bundle

The target is signed integer current cohomology. The isomorphism is
characterised by evaluation under I.8.50. No compactness of the base is used. -/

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

local instance supCompareModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance supCompareModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance supCompareModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance supCompareFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance supCompareOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance supCompareOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance supCompareOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance supComparePrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance supComparePrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

/-- Current cohomology for the dual flat cocycle, using the actual integer grading. -/
abbrev DualSupportedCurrent (q : ℕ) :=
  (c.dualLinearCocycle (r := r) hc).nativeCompactCohomology
    (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) (q : ℤ)

variable (p q : ℕ) (h : p+q=n)
    [FiniteDimensional ℂ (c.primalFrechetDeRham hc A p)]
    [FiniteDimensional ℂ (c.primalFrechetDeRham hc A (p+1))]

def supportedCurrentEvaluation :
    DualSupportedCurrent c hc A q ≃ₗ[ℂ] Module.Dual ℂ (c.primalFrechetDeRham hc A p) := by
  let d := c.dualLinearCocycle (r := r) hc
  let hd := c.dualLinearCocycle_flat (r := r) hc
  let B := c.dualAdaptedCenters hc A
  let := (c.primalFrechetCohomologyContinuousEquiv hc A p).toLinearEquiv.finiteDimensional
  let := (c.primalFrechetCohomologyContinuousEquiv hc A (p+1)).toLinearEquiv.finiteDimensional
  have hdg : (q : ℤ)=(Module.finrank ℝ (Fin n → ℝ) : ℕ)-(p : ℤ) := by simp; omega
  exact ((d.nativeCompactDegreeEquiv hd B _ _ hdg).trans
    (d.nativeCompactFiniteDuality hd B p)).trans
      (c.primalFrechetCohomologyContinuousEquiv hc A p).toLinearEquiv.dualMap

def supportedIntegrationEquiv :
    c.nativeCompactSupportDeRham hc A q ≃ₗ[ℂ] DualSupportedCurrent c hc A q :=
  (AlgebraicPairing.transpose (dualFirstPoincareEquiv c hc A O K p q h)).trans
    (supportedCurrentEvaluation c hc A p q h).symm

theorem supportedIntegrationEquiv_eval (x : c.primalFrechetDeRham hc A p)
    (y : c.nativeCompactSupportDeRham hc A q) :
    supportedCurrentEvaluation c hc A p q h (supportedIntegrationEquiv c hc A O K p q h y) x=
      dualFirstPoincareEquiv c hc A O K p q h x y := by
  rw [supportedIntegrationEquiv,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem supportedIntegrationEquiv_integral (α : FlatPrimalDeRham.cycles c hc A p)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q) :
    supportedCurrentEvaluation c hc A p q h
      (supportedIntegrationEquiv c hc A O K p q h (c.nativeCompactSupportClassOf hc A q η))
      (c.primalFrechetClassOf hc A p α)=
        (-1 : ℂ)^(p*q) * NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K α.val
          ((A.formCover (Fin q)).openTopEquiv K η.val) := by
  rw [supportedIntegrationEquiv_eval,dualFirstPoincareEquiv_integral]

theorem supportedIntegrationEquiv_unique (y : c.nativeCompactSupportDeRham hc A q)
    (T : DualSupportedCurrent c hc A q)
    (hT : ∀ x, supportedCurrentEvaluation c hc A p q h T x=dualFirstPoincareEquiv c hc A O K p q h x y) :
    T=supportedIntegrationEquiv c hc A O K p q h y := by
  apply (supportedCurrentEvaluation c hc A p q h).injective
  apply LinearMap.ext
  intro x
  rw [supportedIntegrationEquiv_eval,hT]

include O K h in
theorem supportedCurrent_finite : FiniteDimensional ℂ (DualSupportedCurrent c hc A q) := by
  let := AlgebraicPairing.finite_right (frechetPoincareEquiv c hc A O K p q h)
  exact (supportedIntegrationEquiv c hc A O K p q h).finiteDimensional

include O K h in
theorem supportedCurrent_finrank :
    Module.finrank ℂ (c.primalFrechetDeRham hc A p)=Module.finrank ℂ (DualSupportedCurrent c hc A q) :=
  (compactSupport_finrank c hc A O K p q h).trans (supportedIntegrationEquiv c hc A O K p q h).finrank_eq

end ANNS.NativeFixedIntegration
