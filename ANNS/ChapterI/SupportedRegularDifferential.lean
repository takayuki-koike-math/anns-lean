module

public import ANNS.ChapterI.SupportedRegularCurrent

/-! # I.8.53. The geometric signed transpose commutes with the compact-support integral -/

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

local instance instSupportedRegularDifferentialModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularDifferentialModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularDifferentialModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularDifferentialFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance instSupportedRegularDifferentialOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularDifferentialOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularDifferentialOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularDifferentialPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularDifferentialPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local notation "D" => c.dualAdaptedCenters hc A
local notation "δ" => CousinData.Cocycle.nativeDualD (c.dualLinearCocycle (r := r) hc)
  (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)
local notation "∂₀" => NativeOpenCompact.d A (c.nativeConnection hc A) ⊤

def bidualOpen (p : ℕ) : Forms D p ≃ₗ[ℂ] Primal.Open.Space A ⊤ p :=
  (c.bidualFormsEquiv hc A p).trans (Primal.Open.globalEquiv A p).symm

omit [T2Space M] [SigmaCompactSpace M] in
theorem bidualOpen_d (p : ℕ) (α : Forms D p) :
    bidualOpen c hc A (p+1) (δ p α) =
      NativeOpenFlat.d c hc A ⊤ p (bidualOpen c hc A p α) := by
  apply (Primal.Open.globalEquiv A (p+1)).injective
  have he := Primal.Open.globalEquiv_d A (c.nativePrimalConnection hc A) (bidualOpen c hc A p α)
  refine Eq.trans ?_ he.symm
  simp only [bidualOpen,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact c.fromBidualForms_d hc A p α

include K in
theorem ordinaryFirstTest_d (p q : ℕ) (h : n=p+q+1) (η : OpenTests A ⊤ q) (α : Forms D p) :
    ordinaryFirstTest c hc A O p (q+1) (by omega) (∂₀ q η) α =
      (-1:ℂ)^(p+1) * ordinaryFirstTest c hc A O (p+1) q (by omega) η (δ p α) := by
  rw [ordinaryFirstTest_open c hc A O K,ordinaryFirstTest_open c hc A O K]
  have he := integration_unsigned_d c hc A O K ⊤ p q h (bidualOpen c hc A p α)
  rw [← bidualOpen_d] at he
  exact congrArg (fun T : NativeOpenCurrents.Current A ⊤ q ↦ T η) he

include K in
theorem supportedRegular_d_apply (p q : ℕ) (h : n=p+q+1) (η : OpenTests A ⊤ q) (α : Forms D p) :
    supportedRegular c hc A O p (q+1) (by omega) (∂₀ q η) α =
      CurrentSigns.sign n p * supportedRegular c hc A O (p+1) q (by omega) η (δ p α) := by
  change (-1:ℂ)^(p*(q+1)) * ordinaryFirstTest c hc A O p (q+1) _ (∂₀ q η) α =
    CurrentSigns.sign n p * ((-1:ℂ)^((p+1)*q) *
      ordinaryFirstTest c hc A O (p+1) q _ η (δ p α))
  rw [ordinaryFirstTest_d c hc A O K p q h,CurrentSigns.sign_of_degree n p q h,
    ← mul_assoc,← mul_assoc,← pow_add,← pow_add]
  rw [show p*(q+1)+(p+1)=p*q+1+2*p by ring, show q+1+(p+1)*q=p*q+1+2*q by ring,
    pow_add _ _ (2*p),pow_add _ _ (2*q),pow_mul,pow_mul]
  simp

include K in
theorem supportedRegular_d (p q : ℕ) (h : n=p+q+1) (η : OpenTests A ⊤ q) :
    supportedRegular c hc A O p (q+1) (by omega) (∂₀ q η) =
      compactCurrentD (p := p) D
        ((c.dualLinearCocycle (r := r) hc).nativeConnection (c.dualLinearCocycle_flat hc) D) q
        (supportedRegular c hc A O (p+1) q (by omega) η) := by
  apply ContinuousLinearMap.ext
  intro α
  rw [supportedRegular_d_apply c hc A O K p q h,CurrentSigns.sign_of_degree n p q h]
  rfl

end ANNS.NativeFixedIntegration
