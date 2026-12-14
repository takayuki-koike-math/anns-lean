module

public import ANNS.ChapterI.NativeDualTranspose
public import ANNS.ChapterI.StrongKernelDuality

/-! # I.8.53. Strong duality and countable dimension from a full pairing -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection FlatBundleCurrents CategoryTheory

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

local instance instNativeStrongDuality1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instNativeStrongDuality2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instNativeStrongDuality3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instNativeStrongDuality4 (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance instNativeStrongDuality5 : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance instNativeStrongDuality6 : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance

local instance instNativeStrongDuality7 : ∀ p,TopologicalSpace (Forms A p) := fun _ ↦ inferInstance

local instance instFrechetDuality5 (p : ℕ) : IsUniformAddGroup (Forms A p) := (A.formCover (Fin p)).compatible_uniformAddGroup
local instance instFrechetDuality6 (p : ℕ) : CompleteSpace (Forms A p) := (A.formCover (Fin p)).compatible_complete
local instance instFrechetDuality7 (p : ℕ) : FirstCountableTopology (Forms A p) := (A.formCover (Fin p)).compatible_firstCountable
local instance instFrechetDuality8 (p : ℕ) : ContinuousSMul ℝ (Forms A p) := (A.formCover (Fin p)).compatible_continuousSMul_real
local instance instFrechetDuality9 (p : ℕ) : PolynormableSpace ℂ (Forms A p) :=
  ((A.formCover (Fin p)).withCoordinateSeminorms (Module.finBasis ℝ E)).toPolynormableSpace

variable (p : ℕ) {Z : Type*} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [ContinuousSMul ℂ Z] (e : c.nativeDeRham hc A p ≃ₗ[ℂ] Module.Dual ℂ Z)
    (he : ∀ z, Continuous fun x ↦ e (c.nativeDualClassOf hc A p x) z)
    (hc' : ∀ x, Continuous (e x))

/-- The original de Rham topology is the topology of bounded convergence. -/
def nativeDeRhamStrong : c.nativeDeRham hc A p ≃L[ℂ] StrongDual ℂ Z :=
  FullTestDuality.kernelStrong (smoothDCLM (p := p) A (c.nativeConnection hc A))
    (c.nativeDualClassOf hc A p) (c.nativeDualClassOf_isQuotientMap hc A p) e he hc'

theorem nativeDeRhamStrong_apply (x : c.nativeDeRham hc A p) (z : Z) :
    c.nativeDeRhamStrong hc A p e he hc' x z = e x z := rfl

omit [TopologicalSpace Z] [ContinuousSMul ℂ Z] in
include he in
theorem nativeDeRham_dual_countable {I : Type*} (b : Module.Basis I ℂ Z) : Countable I := by
  let g := smoothDCLM (p := p) A (c.nativeConnection hc A)
  let : FirstCountableTopology g.ker :=
    Topology.IsInducing.firstCountableTopology (f := g.ker.subtype) .subtypeVal
  exact FullTestDuality.basis_countable (E := ↥g.ker)
    (c.nativeDualClassOf hc A p) (c.nativeDualClassOf_isQuotientMap hc A p).surjective e he b

end ANNS.CousinData.Cocycle
