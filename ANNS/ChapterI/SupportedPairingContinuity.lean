module

public import ANNS.ChapterI.SupportedRegularComparison
public import ANNS.ChapterI.NativePoincareTheorem

/-! # I.8.53. Separate continuity on the original test cycles -/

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

local instance instSupportedPairingContinuityModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedPairingContinuityModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedPairingContinuityModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedPairingContinuityFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance instSupportedPairingContinuityOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedPairingContinuityOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedPairingContinuityOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedPairingContinuityPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance instSupportedPairingContinuityPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local notation "D" => c.dualAdaptedCenters hc A
local notation "δ" => CousinData.Cocycle.nativeDualD (c.dualLinearCocycle (r := r) hc)
  (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)
local notation "∂₀" => NativeOpenCompact.d A (c.nativeConnection hc A) ⊤

local notation "d₀" => c.dualLinearCocycle (r := r) hc
local notation "hd₀" => c.dualLinearCocycle_flat (r := r) hc

variable (p q : ℕ) (h : p+q=n)

/-- Use the native bidual test complex, including its original quotient topology. -/
def dualTestEquiv :
    (d₀).nativeDeRham hd₀ D p ≃ₗ[ℂ] Module.Dual ℂ (c.nativeCompactSupportDeRham hc A q) :=
  (c.primalFrechetCohomologyContinuousEquiv hc A p).symm.toLinearEquiv.trans
    (dualFirstPoincareEquiv c hc A O K p q h)

omit [T2Space M] [SigmaCompactSpace M] in
theorem testCycle_surjective : Surjective (testCycle c hc A p) := by
  intro α
  refine ⟨⟨c.bidualFormsEquiv hc A p α.val,?_⟩,Subtype.ext
    ((c.bidualFormsEquiv hc A p).symm_apply_apply α.val)⟩
  change FlatPrimalDeRham.d c hc A p (c.fromBidualForms hc A α.val) = 0
  rw [← c.fromBidualForms_d]
  change c.bidualFormsEquiv hc A (p+1) (δ p α.val) = 0
  rw [show δ p α.val = 0 from α.property,map_zero]

theorem dualTestEquiv_classOf (α : NonnegativeCohomology.cycles δ p)
    (η : NonnegativeCohomology.cycles ∂₀ q) :
    dualTestEquiv c hc A O K p q h ((d₀).nativeDualClassOf hd₀ D p α)
      (c.nativeCompactSupportClassOf hc A q η) = supportedRegular c hc A O p q h η.val α.val := by
  obtain ⟨a,rfl⟩ := testCycle_surjective c hc A p α
  rw [← testCycle_class]
  let e := c.primalFrechetCohomologyContinuousEquiv hc A p
  change dualFirstPoincareEquiv c hc A O K p q h (e.symm (e _)) _ = _
  rw [e.symm_apply_apply,dualFirstPoincareEquiv_integral,supportedRegular_apply c hc A O K]
  have he : c.bidualFormsEquiv hc A p (testCycle c hc A p a).val = a.val :=
    (c.bidualFormsEquiv hc A p).apply_symm_apply a.val
  rw [he]

theorem dualTestEquiv_continuous (y : c.nativeCompactSupportDeRham hc A q) :
    Continuous fun α ↦ dualTestEquiv c hc A O K p q h ((d₀).nativeDualClassOf hd₀ D p α) y := by
  induction y using Quotient.inductionOn with
  | _ η =>
    exact ((supportedRegular c hc A O p q h η.val).continuous.comp continuous_subtypeVal).congr
      fun α ↦ (dualTestEquiv_classOf c hc A O K p q h α η).symm

theorem compactSupportIntegrationEquiv_classOf (H : PoincareHypotheses n M)
    (η : NonnegativeCohomology.cycles ∂₀ q) :
    compactSupportIntegrationEquiv c hc A O K H p q h (c.nativeCompactSupportClassOf hc A q η) =
      supportedRegularClass c hc A O K p q h η := by
  let := ordinary_finite c hc A O K H p
  let := ordinary_finite c hc A O K H (p+1)
  exact supportedIntegrationEquiv_classOf c hc A O K p q h η

end ANNS.NativeFixedIntegration
