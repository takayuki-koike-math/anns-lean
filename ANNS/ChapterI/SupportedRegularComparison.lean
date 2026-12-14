module

public import ANNS.ChapterI.SupportedRegularCocycles

/-! # I.8.53. Compact integration is represented by the literal dual-first current -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Filter Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance instSupportedRegularComparisonModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularComparisonModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularComparisonModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularComparisonFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance instSupportedRegularComparisonOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularComparisonOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularComparisonOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularComparisonPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularComparisonPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local notation "D" => c.dualAdaptedCenters hc A
local notation "δ" => CousinData.Cocycle.nativeDualD (c.dualLinearCocycle (r := r) hc)
  (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)
local notation "∂₀" => NativeOpenCompact.d A (c.nativeConnection hc A) ⊤

local notation "d₀" => c.dualLinearCocycle (r := r) hc
local notation "hd₀" => c.dualLinearCocycle_flat (r := r) hc

variable (p q : ℕ) (h : p+q=n)


variable [FiniteDimensional ℂ (c.primalFrechetDeRham hc A p)]
    [FiniteDimensional ℂ (c.primalFrechetDeRham hc A (p+1))]

theorem supportedRegularClass_eval (η : NonnegativeCohomology.cycles ∂₀ q)
    (α : FlatPrimalDeRham.cycles c hc A p) :
    supportedCurrentEvaluation c hc A p q h (supportedRegularClass c hc A O K p q h η)
      (c.primalFrechetClassOf hc A p α) =
        supportedRegular c hc A O p q h η.val ((testCycle c hc A p α).val) := by
  let := (c.primalFrechetCohomologyContinuousEquiv hc A p).toLinearEquiv.finiteDimensional
  let := (c.primalFrechetCohomologyContinuousEquiv hc A (p+1)).toLinearEquiv.finiteDimensional
  let e := (d₀).nativeCompactDegreeEquiv hd₀ D (q:ℤ)
    ((Module.finrank ℝ (Fin n → ℝ) : ℕ)-(p:ℤ)) (by simp; omega)
  let z := (d₀).nativeCompactClass hd₀ D p (supportedRegular c hc A O p q h η.val)
    (supportedRegular_closed c hc A O K p q h η)
  change (d₀).nativeCompactFiniteDuality hd₀ D p (e (e.symm z))
    (c.primalFrechetCohomologyContinuousEquiv hc A p (c.primalFrechetClassOf hc A p α)) = _
  rw [e.apply_symm_apply,testCycle_class]
  exact (d₀).nativeCompactClass_evaluation hd₀ D p _ _ _

theorem supportedRegularClass_integral (η : NonnegativeCohomology.cycles ∂₀ q)
    (α : FlatPrimalDeRham.cycles c hc A p) :
    supportedCurrentEvaluation c hc A p q h (supportedRegularClass c hc A O K p q h η)
      (c.primalFrechetClassOf hc A p α) =
        (-1:ℂ)^(p*q) * NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K
          α.val ((A.formCover (Fin q)).openTopEquiv K η.val) := by
  rw [supportedRegularClass_eval,supportedRegular_apply c hc A O K]
  have he : c.bidualFormsEquiv hc A p (testCycle c hc A p α).val = α.val :=
    (c.bidualFormsEquiv hc A p).apply_symm_apply α.val
  rw [he]

/-- The abstract inverse-evaluation construction sends each class to the
current of integration of its original representative, in both endpoint degrees too. -/
theorem supportedIntegrationEquiv_classOf (η : NonnegativeCohomology.cycles ∂₀ q) :
    supportedIntegrationEquiv c hc A O K p q h (c.nativeCompactSupportClassOf hc A q η) =
      supportedRegularClass c hc A O K p q h η := by
  apply (supportedCurrentEvaluation c hc A p q h).injective
  apply LinearMap.ext
  intro x
  obtain ⟨α,ha⟩ := FlatPrimalDeRham.classOf_surjective c hc A p
    (c.primalFrechetAlgebraicEquiv hc A p x)
  have he : c.primalFrechetClassOf hc A p α = x :=
    (c.primalFrechetAlgebraicEquiv hc A p).injective
      ((c.primalFrechetAlgebraicEquiv_classOf hc A p α).trans ha)
  rw [← he,supportedIntegrationEquiv_integral,supportedRegularClass_integral]

end ANNS.NativeFixedIntegration
