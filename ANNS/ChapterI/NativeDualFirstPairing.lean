module

public import ANNS.ChapterI.NativeGlobalPairing

/-! # I.8.49, equation (44). The compactly supported dual form comes first

The regular current uses primal-first contraction. Write the reversed
product with the Koszul factor (-1)^(pq), including in odd bidegrees. -/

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

local instance dualFirstModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance dualFirstModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance dualFirstModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance dualFirstFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance dualFirstOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance dualFirstOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance dualFirstOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance dualFirstPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance dualFirstPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

def blockSign (p q : ℕ) (X : Type*) [AddCommGroup X] [Module ℂ X] :
    X ≃ₗ[ℂ] X where
  toFun x := (-1 : ℂ)^(p*q) • x
  invFun x := (-1 : ℂ)^(p*q) • x
  left_inv x := by dsimp only; rw [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
  right_inv x := by dsimp only; rw [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

variable (p q : ℕ) (h : p+q=n)

def dualFirstPoincareEquiv :
    c.primalFrechetDeRham hc A p ≃ₗ[ℂ] Module.Dual ℂ (c.nativeCompactSupportDeRham hc A q) :=
  (frechetPoincareEquiv c hc A O K p q h).trans (blockSign p q _)

theorem dualFirstPoincareEquiv_integral (α : FlatPrimalDeRham.cycles c hc A p)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q) :
    dualFirstPoincareEquiv c hc A O K p q h (c.primalFrechetClassOf hc A p α)
      (c.nativeCompactSupportClassOf hc A q η)=
        (-1 : ℂ)^(p*q) * NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K α.val
          ((A.formCover (Fin q)).openTopEquiv K η.val) :=
  congrArg (fun z ↦ (-1 : ℂ)^(p*q) * z) (frechetPoincareEquiv_integral c hc A O K p q h α η)

variable [FiniteDimensional ℂ (c.primalFrechetDeRham hc A p)]

def dualFirstPoincareContinuousEquiv :
    c.primalFrechetDeRham hc A p ≃L[ℂ] StrongDual ℂ (c.nativeCompactSupportDeRham hc A q) := by
  let := c.primalFrechet_t2_of_finite hc A p
  let := AlgebraicPairing.finite_right (frechetPoincareEquiv c hc A O K p q h)
  let := compactSupport_t2 c hc A O K p q h
  exact ((dualFirstPoincareEquiv c hc A O K p q h).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

theorem dualFirstPoincareContinuousEquiv_apply (x : c.primalFrechetDeRham hc A p)
    (y : c.nativeCompactSupportDeRham hc A q) :
    dualFirstPoincareContinuousEquiv c hc A O K p q h x y=
      dualFirstPoincareEquiv c hc A O K p q h x y := rfl

end ANNS.NativeFixedIntegration
