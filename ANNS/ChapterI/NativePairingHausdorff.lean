module

public import ANNS.ChapterI.NativeGeneralDuality
public import ANNS.ChapterI.AlgebraicPairingConsequences

/-! # Every algebraic functional on compact-support cohomology is continuous

The quotient topology comes from LF tests. The duality theorem represents
each functional by a smooth form. Its integral is continuous on tests. -/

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

local instance hausPairModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance hausPairModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance hausPairModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance hausPairFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance

variable (U : Opens M)

local instance hausPairOpenGroup : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance hausPairOpenModule : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance hausPairOpenTopology : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance hausPairPrimalGroup : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance hausPairPrimalModule : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

variable (p q : ℕ) (h : p+q=n)

theorem openPoincarePairing_continuous_right (x : NativeOpenFlat.Cohomology c hc A U p) :
    Continuous (openPoincarePairing c hc A O K U p q h x) := by
  refine Quotient.inductionOn x ?_
  intro α
  apply (NonnegativeCohomology.boundaries (NativeOpenCompact.d A (c.nativeConnection hc A) U)
    (NativeOpenCompact.d_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U) q).isQuotientMap_mkQ.continuous_iff.mpr
  exact (integration c hc A O K U p q h α.val).continuous.comp continuous_subtypeVal

include O K h in
theorem openCompactDual_continuous (f : Module.Dual ℂ (NativeOpenCompact.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U q)) :
    Continuous f := by
  obtain ⟨x,rfl⟩ := (openPoincarePairing_bijective c hc A O K U p q h).surjective f
  exact openPoincarePairing_continuous_right c hc A O K U p q h x

include O K h in
theorem openCompact_t2 : T2Space (NativeOpenCompact.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U q) :=
  AlgebraicPairing.t2_right (openPoincareEquiv c hc A O K U p q h)
    (openPoincarePairing_continuous_right c hc A O K U p q h)

end ANNS.NativeFixedIntegration
