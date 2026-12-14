module

public import ANNS.ChapterI.SupportedRegularIntegral

/-! # I.8.53. A compactly supported form as a current on all smooth forms -/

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

local instance instSupportedRegularCurrentModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularCurrentModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularCurrentModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularCurrentFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance instSupportedRegularCurrentOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularCurrentOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularCurrentOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularCurrentPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularCurrentPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

variable (p q : ℕ) (h : p+q=n)

local notation "D" => c.dualAdaptedCenters hc A
local notation "X" => Fin n → ℝ

/-- Compact-support integral on every smooth test, before taking cycles.
Here we keep the ordinary form first. -/
def ordinaryFirstTest (η : OpenTests A ⊤ q) : StrongDual ℂ (Forms D p) :=
  reverseIntegral c hc A O p q h η.val ((A.formCover (Fin q)).openCarrier ⊤ η)

theorem ordinaryFirstTest_apply (η : OpenTests A ⊤ q) (α : Forms D p) :
    ordinaryFirstTest c hc A O p q h η α =
      NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K
        (c.bidualFormsEquiv hc A p α) ((A.formCover (Fin q)).openTopEquiv K η) := by
  rw [ordinaryFirstTest,reverseIntegral_apply,NativeRegularCurrent.regularLM_apply
    A (orderedBasis n p q h) volume O K _ _ ((A.formCover (Fin q)).openCarrier ⊤ η)
      ((A.formCover (Fin q)).openCarrier_supported ⊤ η)]
  rfl

theorem ordinaryFirstTest_open (η : OpenTests A ⊤ q) (α : Forms D p) :
    ordinaryFirstTest c hc A O p q h η α =
      integration c hc A O K ⊤ p q h
        ((Primal.Open.globalEquiv A p).symm (c.bidualFormsEquiv hc A p α)) η := by
  rw [ordinaryFirstTest_apply c hc A O K]
  change _ = NativeRegularCurrent.openCurrent A (orderedBasis n p q h) volume O K ⊤ _ η
  rw [NativeRegularCurrent.openCurrent_top, LinearEquiv.apply_symm_apply]
  rfl

/-- Dual-first order as printed on p.172. The current has no dependence on an exhaustion. -/
def supportedRegular (η : OpenTests A ⊤ q) : StrongDual ℂ (Forms D p) :=
  (-1:ℂ)^(p*q) • ordinaryFirstTest c hc A O p q h η

theorem supportedRegular_apply (η : OpenTests A ⊤ q) (α : Forms D p) :
    supportedRegular c hc A O p q h η α =
      (-1:ℂ)^(p*q) * NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K
        (c.bidualFormsEquiv hc A p α) ((A.formCover (Fin q)).openTopEquiv K η) := by
  rw [← ordinaryFirstTest_apply]
  rfl

def supportedRegularLM : OpenTests A ⊤ q →ₗ[ℂ] StrongDual ℂ (Forms D p) where
  toFun := supportedRegular c hc A O p q h
  map_add' η θ := by
    apply ContinuousLinearMap.ext
    intro α
    simp only [supportedRegular,add_apply,smul_apply,ordinaryFirstTest_open c hc A O K]
    rw [map_add,smul_add]
  map_smul' z η := by
    apply ContinuousLinearMap.ext
    intro α
    simp only [supportedRegular,smul_apply,ordinaryFirstTest_open c hc A O K,RingHom.id_apply]
    rw [map_smul,smul_comm]

end ANNS.NativeFixedIntegration
