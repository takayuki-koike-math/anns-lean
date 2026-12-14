module

public import ANNS.ChapterI.SupportedPairingContinuity
public import ANNS.ChapterI.NativeClosedCohomology

/-! # I.8.53. The compact transpose and closed range on unrestricted ends -/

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

local instance instSupportedDualTransposeModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedDualTransposeModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedDualTransposeModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedDualTransposeFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance instSupportedDualTransposeOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedDualTransposeOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedDualTransposeOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedDualTransposePrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance instSupportedDualTransposePrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local notation "D" => c.dualAdaptedCenters hc A
local notation "δ" => CousinData.Cocycle.nativeDualD (c.dualLinearCocycle (r := r) hc)
  (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)
local notation "∂₀" => NativeOpenCompact.d A (c.nativeConnection hc A) ⊤

local notation "d₀" => c.dualLinearCocycle (r := r) hc
local notation "hd₀" => c.dualLinearCocycle_flat (r := r) hc

variable (p q : ℕ) (h : p+q=n)

/-- Compactly supported classes represent exactly the continuous functionals
on the ordinary de Rham quotient, with no finite-type condition. -/
def compactTranspose :
    c.nativeCompactSupportDeRham hc A q ≃ₗ[ℂ] StrongDual ℂ ((d₀).nativeDeRham hd₀ D p) :=
  (d₀).nativeDeRhamTranspose hd₀ D p (dualTestEquiv c hc A O K p q h)
    (dualTestEquiv_continuous c hc A O K p q h)

theorem compactTranspose_apply (y : c.nativeCompactSupportDeRham hc A q)
    (x : (d₀).nativeDeRham hd₀ D p) :
    compactTranspose c hc A O K p q h y x = dualTestEquiv c hc A O K p q h x y := rfl

theorem compactTranspose_classOf (η : NonnegativeCohomology.cycles ∂₀ q)
    (α : NonnegativeCohomology.cycles δ p) :
    compactTranspose c hc A O K p q h (c.nativeCompactSupportClassOf hc A q η)
      ((d₀).nativeDualClassOf hd₀ D p α) = supportedRegular c hc A O p q h η.val α.val :=
  dualTestEquiv_classOf c hc A O K p q h α η

include O K in
theorem dualTest_hausdorff : T2Space ((d₀).nativeDeRham hd₀ D p) := by
  by_cases hp : p ≤ n
  · exact (d₀).nativeDeRham_t2_of_pairing hd₀ D p
      (dualTestEquiv c hc A O K p (n-p) (by omega))
      (dualTestEquiv_continuous c hc A O K p (n-p) (by omega))
  · exact (d₀).nativeDeRham_t2_above hd₀ D p (by simpa using lt_of_not_ge hp)

include O K in
theorem ordinary_hausdorff : T2Space (c.primalFrechetDeRham hc A p) := by
  let := dualTest_hausdorff c hc A O K p
  exact T2Space.of_injective_continuous
    (c.primalFrechetCohomologyContinuousEquiv hc A p).injective
    (c.primalFrechetCohomologyContinuousEquiv hc A p).continuous

include O K in
theorem dualTest_closed_range :
    IsClosed ((smoothDCLM (p := p) D ((d₀).nativeConnection hd₀ D)).range :
      Set (Forms D (p+1))) := by
  let := dualTest_hausdorff c hc A O K (p+1)
  exact (d₀).nativeDualD_range_closed_of_t2 hd₀ D p

end ANNS.NativeFixedIntegration
