module

public import ANNS.ChapterI.SupportedDualTranspose
public import ANNS.ChapterI.CompactCurrentEvaluation

/-! # I.8.53. Compact support comparison on general oriented manifolds -/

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

local instance instSupportedIntegrationGeneralModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedIntegrationGeneralModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedIntegrationGeneralModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedIntegrationGeneralFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance instSupportedIntegrationGeneralOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedIntegrationGeneralOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedIntegrationGeneralOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedIntegrationGeneralPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance instSupportedIntegrationGeneralPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local notation "D" => c.dualAdaptedCenters hc A
local notation "δ" => CousinData.Cocycle.nativeDualD (c.dualLinearCocycle (r := r) hc)
  (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)
local notation "∂₀" => NativeOpenCompact.d A (c.nativeConnection hc A) ⊤

local notation "d₀" => c.dualLinearCocycle (r := r) hc
local notation "hd₀" => c.dualLinearCocycle_flat (r := r) hc

variable (p q : ℕ) (h : p+q=n)

/-- Duality for the actual signed current complex in complementary degree.
The Hausdorff input to I.8.50 is now a consequence of integration. -/
def supportedEvaluationGeneral :
    DualSupportedCurrent c hc A q ≃ₗ[ℂ] StrongDual ℂ ((d₀).nativeDeRham hd₀ D p) := by
  let := dualTest_hausdorff c hc A O K (p+1)
  exact ((d₀).nativeCompactDegreeEquiv hd₀ D (q:ℤ)
    ((Module.finrank ℝ (Fin n → ℝ) : ℕ)-(p:ℤ)) (by simp; omega)).trans
      ((d₀).nativeCompactDuality hd₀ D p)

/-- I.8.53, compact support comparison without any restriction on the ends. -/
def supportedIntegrationGeneral :
    c.nativeCompactSupportDeRham hc A q ≃ₗ[ℂ] DualSupportedCurrent c hc A q :=
  (compactTranspose c hc A O K p q h).trans (supportedEvaluationGeneral c hc A O K p q h).symm

theorem supportedIntegrationGeneral_eval (y : c.nativeCompactSupportDeRham hc A q)
    (x : (d₀).nativeDeRham hd₀ D p) :
    supportedEvaluationGeneral c hc A O K p q h (supportedIntegrationGeneral c hc A O K p q h y) x =
      dualTestEquiv c hc A O K p q h x y := by
  rw [supportedIntegrationGeneral, LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    compactTranspose_apply]

theorem supportedEvaluationGeneral_classOf (η : NonnegativeCohomology.cycles ∂₀ q)
    (α : NonnegativeCohomology.cycles δ p) :
    supportedEvaluationGeneral c hc A O K p q h (supportedRegularClass c hc A O K p q h η)
      ((d₀).nativeDualClassOf hd₀ D p α) = supportedRegular c hc A O p q h η.val α.val := by
  let := dualTest_hausdorff c hc A O K (p+1)
  let e := (d₀).nativeCompactDegreeEquiv hd₀ D (q:ℤ)
    ((Module.finrank ℝ (Fin n → ℝ) : ℕ)-(p:ℤ)) (by simp; omega)
  let z := (d₀).nativeCompactClass hd₀ D p (supportedRegular c hc A O p q h η.val)
    (supportedRegular_closed c hc A O K p q h η)
  change (d₀).nativeCompactDuality hd₀ D p (e (e.symm z))
    ((d₀).nativeDualClassOf hd₀ D p α) = _
  rw [e.apply_symm_apply]
  exact (d₀).nativeCompactClass_continuous_eval hd₀ D p _ _ _

/-- The isomorphism acts on every compactly supported closed form by integration. -/
theorem supportedIntegrationGeneral_classOf (η : NonnegativeCohomology.cycles ∂₀ q) :
    supportedIntegrationGeneral c hc A O K p q h (c.nativeCompactSupportClassOf hc A q η) =
      supportedRegularClass c hc A O K p q h η := by
  apply (supportedEvaluationGeneral c hc A O K p q h).injective
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨α,rfl⟩ := ((d₀).nativeDualClassOf_isQuotientMap hd₀ D p).surjective x
  rw [supportedIntegrationGeneral_eval,dualTestEquiv_classOf,supportedEvaluationGeneral_classOf]

theorem supportedIntegrationGeneral_eq (H : PoincareHypotheses n M) :
    supportedIntegrationGeneral c hc A O K p q h =
      compactSupportIntegrationEquiv c hc A O K H p q h := by
  apply LinearEquiv.ext
  intro y
  induction y using Quotient.inductionOn with
  | _ η =>
    exact (supportedIntegrationGeneral_classOf c hc A O K p q h η).trans
      (compactSupportIntegrationEquiv_classOf c hc A O K p q h H η).symm

end ANNS.NativeFixedIntegration
