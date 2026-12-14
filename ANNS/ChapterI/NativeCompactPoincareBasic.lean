module

public import ANNS.ChapterI.NativeGeneralCompactIntegration
public import ANNS.ChapterI.NativeDualPairing

/-! # Compact Poincare duality for actual nontrivial flat coefficients

The map is the already constructed intrinsic integral, followed by evaluation
of compact currents on dual-coefficient de Rham classes. The finite-dimensionality hypotheses are explicit here; separate geometric
theorems discharge them from a finite good cover or a supplied triangulation.
No duality or de Rham comparison is included among the inputs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [CompactSpace M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance nativeCompactPoincareBasic1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeCompactPoincareBasic2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeCompactPoincareBasic3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeCompactPoincareBasic4 (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance nativeCompactPoincareBasic5 : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance nativeCompactPoincareBasic6 : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance
local instance nativeCompactPoincareBasic7 : ∀ p,TopologicalSpace (Forms A p) := fun _ ↦ inferInstance

def compactPoincareEquivOfFinite (p q : ℕ) (h : p+q=n)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))] :
    FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ] Module.Dual ℂ (c.nativeDeRham hc A q) :=
  (LinearEquiv.ofBijective (compactCohomologyMap c hc A O K p q h)
    (compactCohomologyMap_bijective_general c hc A O K p q h)).trans
      (c.nativeUnsignedFiniteDuality hc A q)

theorem compactPoincareEquivOfFinite_apply (p q : ℕ) (h : p+q=n)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))]
    (x : FlatPrimalDeRham.Cohomology c hc A p) :
    compactPoincareEquivOfFinite c hc A O K p q h x=
      c.nativeUnsignedFiniteDuality hc A q (compactCohomologyMap c hc A O K p q h x) := rfl

theorem compactPoincareEquivOfFinite_integral (p q : ℕ) (h : p+q=n)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))]
    (α : FlatPrimalDeRham.cycles c hc A p)
    (η : NonnegativeCohomology.cycles (c.nativeDualD hc A) q) :
    compactPoincareEquivOfFinite c hc A O K p q h (FlatPrimalDeRham.classOf c hc A p α)
      (c.nativeDualClassOf hc A q η)=
        NativeRegularCurrent.regularLM A (orderedBasis n p q h) MeasureTheory.volume O K α.val
          ((FlatBundleCurrents.compactBaseTestEquiv A K q).symm η.val) := by
  rw [compactPoincareEquivOfFinite_apply,compactCohomologyMap_classOf,
    c.nativeUnsignedFiniteDuality_classOf,compactIntegrationCycles_apply]

end ANNS.NativeFixedIntegration
