module

public import ANNS.ChapterI.NativeDualHausdorff

/-! # The finite-dimensional duality is actual evaluation in every degree -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

local instance nativeDualPairing1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualPairing2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualPairing3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualPairing4 (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance nativeDualPairing5 (p : ℕ) : IsUniformAddGroup (Forms A p) := (A.formCover (Fin p)).compatible_uniformAddGroup
local instance nativeDualPairing6 (p : ℕ) : CompleteSpace (Forms A p) := (A.formCover (Fin p)).compatible_complete
local instance nativeDualPairing7 (p : ℕ) : FirstCountableTopology (Forms A p) := (A.formCover (Fin p)).compatible_firstCountable
local instance nativeDualPairing8 (p : ℕ) : ContinuousSMul ℝ (Forms A p) := (A.formCover (Fin p)).compatible_continuousSMul_real
local instance nativeDualPairing9 (p : ℕ) : PolynormableSpace ℂ (Forms A p) :=
  ((A.formCover (Fin p)).withCoordinateSeminorms (Module.finBasis ℝ E)).toPolynormableSpace
local instance nativeDualPairing10 : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance nativeDualPairing11 : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance
local instance nativeDualPairing12 : ∀ p,TopologicalSpace (Forms A p) := fun _ ↦ inferInstance
local instance nativeDualPairing13 : ∀ p,IsTopologicalAddGroup (Forms A p) := fun _ ↦ inferInstance

def nativeUnsignedFiniteDuality (q : ℕ)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))] :
    ContinuousDualComplex.Cohomology (fun p ↦ smoothDCLM (p := p) A (c.nativeConnection hc A))
      (c.nativeConnection_square hc A) q ≃ₗ[ℂ] Module.Dual ℂ (c.nativeDeRham hc A q) := by
  cases q with
  | zero =>
    exact (ContinuousDualComplex.zeroEquiv _ (c.nativeConnection_square hc A)).trans
      (TopologicalCohomology.finiteZeroAlgebraicDualEquiv _
        (smoothDCLM (p := 1) A (c.nativeConnection hc A)) (c.nativeConnection_square hc A 0) 1 one_ne_zero)
  | succ q =>
    exact (ContinuousDualComplex.successorEquiv _ (c.nativeConnection_square hc A) q).trans
      (TopologicalCohomology.finiteAlgebraicDualEquiv _ _
        (smoothDCLM (p := q+2) A (c.nativeConnection hc A))
        (c.nativeConnection_square hc A q) (c.nativeConnection_square hc A (q+1)))

theorem nativeUnsignedFiniteDuality_classOf (q : ℕ)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))]
    (T : ContinuousDualComplex.cycles (fun p ↦ smoothDCLM (p := p) A (c.nativeConnection hc A)) q)
    (η : NonnegativeCohomology.cycles (c.nativeDualD hc A) q) :
    c.nativeUnsignedFiniteDuality hc A q
      (ContinuousDualComplex.classOf _ (c.nativeConnection_square hc A) q T)
      (c.nativeDualClassOf hc A q η)=T.val η.val := by
  cases q <;> rfl

end ANNS.CousinData.Cocycle
