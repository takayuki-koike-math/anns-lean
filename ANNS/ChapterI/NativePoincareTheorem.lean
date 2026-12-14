module

public import ANNS.ChapterI.NativeExhaustionCore
public import ANNS.ChapterI.NativeFiniteCoreComparison

/-! # ANNS I.8.49 and I.8.53 under the printed hypotheses

Here p is the ordinary degree, denoted q in the text. The complementary
degree is q. No triangulation, good cover, flow or duality input is used. -/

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

local instance srcDualModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance srcDualModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance srcDualModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance srcDualFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance srcDualOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance srcDualOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance srcDualOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance srcDualPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance srcDualPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance srcCompareGlobalGroup : ∀ p,AddCommGroup (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance srcCompareGlobalModule : ∀ p,Module ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance srcCompareGlobalTopology : ∀ p,TopologicalSpace (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance srcCompareGlobalSMul : ∀ p,ContinuousSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance srcCompareGlobalConstSMul : ∀ p,ContinuousConstSMul ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance



local instance srcCompareFormsGroup : ∀ p,AddCommGroup (Primal.Forms A p) := fun _ ↦ inferInstance
local instance srcCompareFormsModule : ∀ p,Module ℂ (Primal.Forms A p) := fun _ ↦ inferInstance


/-- The disjunction in I.8.49. The proof also works without unboundedness
of the image. The latter is retained to make the printed case (ii) literal. -/
def PoincareHypotheses (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] : Prop :=
  CompactSpace M ∨ ∃ f : M → ℝ, ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) ∞ f ∧
    (∀ t : ℝ, IsCompact (f ⁻¹' Iic t)) ∧ ¬ BddAbove (Set.range f) ∧
    BddAbove (f '' {x | ¬ Surjective (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) f x)})

variable (H : PoincareHypotheses n M)

include O K H in
theorem core_of_poincare_hypotheses : HasFiniteCore c hc A := by
  rcases H with h|⟨f,hf,hsub,_,hcrit⟩
  · exact core_compact c hc A
  · exact core_of_bounded_critical_values c hc A O K f hf hsub hcrit

variable (p q : ℕ) (h : p+q=n)

include O K H in
theorem ordinary_finite : FiniteDimensional ℂ (c.primalFrechetDeRham hc A p) :=
  frechet_finite_of_core c hc A (core_of_poincare_hypotheses c hc A O K H) p

include O K H h in
theorem compactSupport_finite : FiniteDimensional ℂ (c.nativeCompactSupportDeRham hc A q) := by
  let := ordinary_finite c hc A O K H p
  exact AlgebraicPairing.finite_right (frechetPoincareEquiv c hc A O K p q h)

include O K H h in
theorem poincare_finrank :
    Module.finrank ℂ (c.primalFrechetDeRham hc A p)=Module.finrank ℂ (c.nativeCompactSupportDeRham hc A q) := by
  let := ordinary_finite c hc A O K H p
  exact compactSupport_finrank c hc A O K p q h

/-- Proposition I.8.49 with the order of factors of (44). -/
def poincareEquiv :
    c.primalFrechetDeRham hc A p ≃L[ℂ] StrongDual ℂ (c.nativeCompactSupportDeRham hc A q) :=
  poincareOfCore c hc A O K p q h (core_of_poincare_hypotheses c hc A O K H)

theorem poincareEquiv_integral (α : FlatPrimalDeRham.cycles c hc A p)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q) :
    poincareEquiv c hc A O K H p q h (c.primalFrechetClassOf hc A p α)
      (c.nativeCompactSupportClassOf hc A q η)=
      (-1 : ℂ)^(p*q) * NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K α.val
        ((A.formCover (Fin q)).openTopEquiv K η.val) :=
  poincareOfCore_integral c hc A O K p q h (core_of_poincare_hypotheses c hc A O K H) α η

/-- Proposition I.8.53, second comparison. The ordinary comparison
`ordinaryGeometricIntegrationEquiv` needs no hypothesis on the ends. -/
def compactSupportIntegrationEquiv :
    c.nativeCompactSupportDeRham hc A q ≃ₗ[ℂ] DualSupportedCurrent c hc A q :=
  supportedIntegrationOfCore c hc A O K p q h (core_of_poincare_hypotheses c hc A O K H)

def compactEvaluationEquiv :
    DualSupportedCurrent c hc A q ≃ₗ[ℂ] Module.Dual ℂ (c.primalFrechetDeRham hc A p) := by
  let := ordinary_finite c hc A O K H p
  let := ordinary_finite c hc A O K H (p+1)
  exact supportedCurrentEvaluation c hc A p q h

theorem compactSupportIntegrationEquiv_eval (x : c.primalFrechetDeRham hc A p)
    (y : c.nativeCompactSupportDeRham hc A q) :
    compactEvaluationEquiv c hc A O K H p q h (compactSupportIntegrationEquiv c hc A O K H p q h y) x=
      poincareEquiv c hc A O K H p q h x y := by
  let := ordinary_finite c hc A O K H p
  let := ordinary_finite c hc A O K H (p+1)
  exact supportedIntegrationEquiv_eval c hc A O K p q h x y

theorem compactSupportIntegrationEquiv_integral (α : FlatPrimalDeRham.cycles c hc A p)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q) :
    compactEvaluationEquiv c hc A O K H p q h
      (compactSupportIntegrationEquiv c hc A O K H p q h (c.nativeCompactSupportClassOf hc A q η))
      (c.primalFrechetClassOf hc A p α)=
      (-1 : ℂ)^(p*q) * NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K α.val
        ((A.formCover (Fin q)).openTopEquiv K η.val) := by
  rw [compactSupportIntegrationEquiv_eval,poincareEquiv_integral]

include O H h in
theorem four_groups_finite :
    FiniteDimensional ℂ (c.primalFrechetDeRham hc A p) ∧
    FiniteDimensional ℂ (OrdinaryCurrent c hc A K p) ∧
    FiniteDimensional ℂ (c.nativeCompactSupportDeRham hc A q) ∧
    FiniteDimensional ℂ (DualSupportedCurrent c hc A q) ∧
    Module.finrank ℂ (c.primalFrechetDeRham hc A p)=Module.finrank ℂ (OrdinaryCurrent c hc A K p) ∧
    Module.finrank ℂ (c.primalFrechetDeRham hc A p)=Module.finrank ℂ (c.nativeCompactSupportDeRham hc A q) ∧
    Module.finrank ℂ (c.nativeCompactSupportDeRham hc A q)=Module.finrank ℂ (DualSupportedCurrent c hc A q) :=
  four_groups_of_core c hc A O K p q h (core_of_poincare_hypotheses c hc A O K H)

end ANNS.NativeFixedIntegration
