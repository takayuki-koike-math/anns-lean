module

public import ANNS.ChapterI.NativePairingNondegenerate
public import ANNS.ChapterI.NativePairingHausdorff
public import ANNS.ChapterI.NativeCompactSupportTopology
public import ANNS.ChapterI.NativePrimalFiniteTopology
public import ANNS.ChapterI.NativeIntegrationGlobalRepresentatives

/-! # I.8.49. Topological Poincaré duality from finite ordinary cohomology in one degree -/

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

local instance globalPairModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance globalPairModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance globalPairModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance globalPairFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance globalPairOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance globalPairOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance globalPairOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance globalPairPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance globalPairPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

variable (p q : ℕ) (h : p+q=n)

def generalPoincareEquiv :
    FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ] Module.Dual ℂ (c.nativeCompactSupportDeRham hc A q) :=
  (NativeOpenFlat.topCohomologyEquiv c hc A p).symm.trans (openPoincareEquiv c hc A O K ⊤ p q h)

theorem generalPoincareEquiv_integral (α : FlatPrimalDeRham.cycles c hc A p)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q) :
    generalPoincareEquiv c hc A O K p q h (FlatPrimalDeRham.classOf c hc A p α)
      (c.nativeCompactSupportClassOf hc A q η)=
        NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K α.val
          ((A.formCover (Fin q)).openTopEquiv K η.val) := by
  change NativeRegularCurrent.openCurrent A (orderedBasis n p q h) volume O K ⊤
    (globalOpenCycles c hc A p α).val η.val=_
  rw [NativeRegularCurrent.openCurrent_top]
  rfl

def frechetPoincareEquiv :
    c.primalFrechetDeRham hc A p ≃ₗ[ℂ] Module.Dual ℂ (c.nativeCompactSupportDeRham hc A q) :=
  (c.primalFrechetAlgebraicEquiv hc A p).trans (generalPoincareEquiv c hc A O K p q h)

theorem frechetPoincareEquiv_integral (α : FlatPrimalDeRham.cycles c hc A p)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q) :
    frechetPoincareEquiv c hc A O K p q h (c.primalFrechetClassOf hc A p α)
      (c.nativeCompactSupportClassOf hc A q η)=
        NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K α.val
          ((A.formCover (Fin q)).openTopEquiv K η.val) := by
  rw [frechetPoincareEquiv,LinearEquiv.trans_apply,c.primalFrechetAlgebraicEquiv_classOf,
    generalPoincareEquiv_integral]

include O K h in
theorem compactSupport_finite_iff :
    FiniteDimensional ℂ (c.primalFrechetDeRham hc A p) ↔
      FiniteDimensional ℂ (c.nativeCompactSupportDeRham hc A q) :=
  AlgebraicPairing.finite_iff (frechetPoincareEquiv c hc A O K p q h)

include O K h in
theorem compactSupport_t2 : T2Space (c.nativeCompactSupportDeRham hc A q) :=
  openCompact_t2 c hc A O K ⊤ p q h

variable [FiniteDimensional ℂ (c.primalFrechetDeRham hc A p)]

include O K h in
theorem compactSupport_finrank :
    Module.finrank ℂ (c.primalFrechetDeRham hc A p)=
      Module.finrank ℂ (c.nativeCompactSupportDeRham hc A q) :=
  AlgebraicPairing.finrank_eq (frechetPoincareEquiv c hc A O K p q h)

def generalPoincareContinuousEquiv :
    c.primalFrechetDeRham hc A p ≃L[ℂ] StrongDual ℂ (c.nativeCompactSupportDeRham hc A q) := by
  let := c.primalFrechet_t2_of_finite hc A p
  let := AlgebraicPairing.finite_right (frechetPoincareEquiv c hc A O K p q h)
  let := compactSupport_t2 c hc A O K p q h
  exact ((frechetPoincareEquiv c hc A O K p q h).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

def generalPoincareTransposeContinuousEquiv :
    c.nativeCompactSupportDeRham hc A q ≃L[ℂ] StrongDual ℂ (c.primalFrechetDeRham hc A p) := by
  let := c.primalFrechet_t2_of_finite hc A p
  let := AlgebraicPairing.finite_right (frechetPoincareEquiv c hc A O K p q h)
  let := compactSupport_t2 c hc A O K p q h
  exact ((AlgebraicPairing.transpose (frechetPoincareEquiv c hc A O K p q h)).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

theorem generalPoincareContinuousEquiv_apply (x : c.primalFrechetDeRham hc A p)
    (y : c.nativeCompactSupportDeRham hc A q) :
    generalPoincareContinuousEquiv c hc A O K p q h x y=frechetPoincareEquiv c hc A O K p q h x y := rfl

theorem generalPoincareTransposeContinuousEquiv_apply (x : c.primalFrechetDeRham hc A p)
    (y : c.nativeCompactSupportDeRham hc A q) :
    generalPoincareTransposeContinuousEquiv c hc A O K p q h y x=
      frechetPoincareEquiv c hc A O K p q h x y := rfl

end ANNS.NativeFixedIntegration
