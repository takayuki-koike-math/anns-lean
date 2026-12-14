module

public import ANNS.ChapterI.SupportedDualTranspose
public import ANNS.ChapterI.NativeStrongDuality

/-! # I.8.49. Strong Poincare duality without finite type -/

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

local instance instPoincareStrongGeneralModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instPoincareStrongGeneralModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instPoincareStrongGeneralModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instPoincareStrongGeneralFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance instPoincareStrongGeneralOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance instPoincareStrongGeneralOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance instPoincareStrongGeneralOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance instPoincareStrongGeneralPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance instPoincareStrongGeneralPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local notation "D" => c.dualAdaptedCenters hc A
local notation "δ" => CousinData.Cocycle.nativeDualD (c.dualLinearCocycle (r := r) hc)
  (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)
local notation "∂₀" => NativeOpenCompact.d A (c.nativeConnection hc A) ⊤

local notation "d₀" => c.dualLinearCocycle (r := r) hc
local notation "hd₀" => c.dualLinearCocycle_flat (r := r) hc

variable (p q : ℕ) (h : p+q=n)

local instance generalDualStrongOpenSMul (U : Opens M) : ∀ k, ContinuousSMul ℂ (OpenTests A U k) :=
  fun k ↦ (A.formCover (Fin k)).openTest_continuousSMul U

include O K p h in
/-- Any algebraic basis of compact support cohomology is countable. -/
theorem compactSupport_countable_basis {I : Type*}
    (b : Module.Basis I ℂ (c.nativeCompactSupportDeRham hc A q)) : Countable I :=
  (d₀).nativeDeRham_dual_countable hd₀ D p (dualTestEquiv c hc A O K p q h)
    (dualTestEquiv_continuous c hc A O K p q h) b

/-- The strong dual part of I.8.49 on an arbitrary oriented sigma-compact manifold. -/
def poincareStrongGeneral :
    c.primalFrechetDeRham hc A p ≃L[ℂ] StrongDual ℂ (c.nativeCompactSupportDeRham hc A q) :=
  (c.primalFrechetCohomologyContinuousEquiv hc A p).trans
    ((d₀).nativeDeRhamStrong hd₀ D p (dualTestEquiv c hc A O K p q h)
      (dualTestEquiv_continuous c hc A O K p q h)
      (fun x ↦ openCompactDual_continuous c hc A O K ⊤ p q h (dualTestEquiv c hc A O K p q h x)))

theorem poincareStrongGeneral_apply (x : c.primalFrechetDeRham hc A p)
    (y : c.nativeCompactSupportDeRham hc A q) :
    poincareStrongGeneral c hc A O K p q h x y = dualFirstPoincareEquiv c hc A O K p q h x y := by
  let e := c.primalFrechetCohomologyContinuousEquiv hc A p
  change dualFirstPoincareEquiv c hc A O K p q h (e.symm (e x)) y = _
  rw [e.symm_apply_apply]

theorem poincareStrongGeneral_integral (α : FlatPrimalDeRham.cycles c hc A p)
    (η : NonnegativeCohomology.cycles ∂₀ q) :
    poincareStrongGeneral c hc A O K p q h (c.primalFrechetClassOf hc A p α)
      (c.nativeCompactSupportClassOf hc A q η) =
        (-1:ℂ)^(p*q) * NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K
          α.val ((A.formCover (Fin q)).openTopEquiv K η.val) := by
  rw [poincareStrongGeneral_apply,dualFirstPoincareEquiv_integral]

theorem poincareStrongGeneral_eq (H : PoincareHypotheses n M) :
    poincareStrongGeneral c hc A O K p q h = poincareEquiv c hc A O K H p q h := by
  apply ContinuousLinearEquiv.ext
  funext x
  apply ContinuousLinearMap.ext
  intro y
  rw [poincareStrongGeneral_apply]
  rfl

end ANNS.NativeFixedIntegration
