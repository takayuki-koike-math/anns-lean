module

public import ANNS.ChapterI.NativeDualTopology
public import ANNS.ChapterI.KernelDualTranspose

/-! # I.8.53. Continuous transpose on the native Frechet quotient -/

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

local instance instNativeDualTranspose1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instNativeDualTranspose2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instNativeDualTranspose3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instNativeDualTranspose4 (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance instNativeDualTranspose5 : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance instNativeDualTranspose6 : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance

local instance instNativeDualTranspose7 : ∀ p,TopologicalSpace (Forms A p) := fun _ ↦ inferInstance

local instance instFrechetTranspose5 (p : ℕ) : IsUniformAddGroup (Forms A p) := (A.formCover (Fin p)).compatible_uniformAddGroup
local instance instFrechetTranspose6 (p : ℕ) : CompleteSpace (Forms A p) := (A.formCover (Fin p)).compatible_complete
local instance instFrechetTranspose7 (p : ℕ) : FirstCountableTopology (Forms A p) := (A.formCover (Fin p)).compatible_firstCountable
local instance instFrechetTranspose8 (p : ℕ) : ContinuousSMul ℝ (Forms A p) := (A.formCover (Fin p)).compatible_continuousSMul_real
local instance instFrechetTranspose9 (p : ℕ) : PolynormableSpace ℂ (Forms A p) :=
  ((A.formCover (Fin p)).withCoordinateSeminorms (Module.finBasis ℝ E)).toPolynormableSpace

open Topology

theorem nativeDualClassOf_isQuotientMap (p : ℕ) :
    IsQuotientMap (c.nativeDualClassOf hc A p) := by
  have h : ⇑(c.nativeDualClassOf hc A p) = (c.nativeDualCohomologyContinuousEquiv hc A p) ∘
      (NonnegativeCohomology.classOf (c.nativeDualD hc A) (c.nativeDualD_square hc A) p) := by
    funext x
    rw [Function.comp_apply,c.nativeDualCohomologyContinuousEquiv_apply]
    rfl
  rw [h]
  exact (c.nativeDualCohomologyContinuousEquiv hc A p).toHomeomorph.isQuotientMap.comp
    isQuotientMap_quot_mk

variable (p : ℕ) {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (e : c.nativeDeRham hc A p ≃ₗ[ℂ] Module.Dual ℂ Z)
    (he : ∀ z, Continuous fun x ↦ e (c.nativeDualClassOf hc A p x) z)

include he in
theorem nativeDeRham_t2_of_pairing : T2Space (c.nativeDeRham hc A p) :=
  FullTestDuality.separated (c.nativeDualClassOf hc A p)
    (c.nativeDualClassOf_isQuotientMap hc A p) e he

def nativeDeRhamTranspose : Z ≃ₗ[ℂ] StrongDual ℂ (c.nativeDeRham hc A p) :=
  FullTestDuality.kernelTranspose (smoothDCLM (p := p) A (c.nativeConnection hc A))
    (c.nativeDualClassOf hc A p) (c.nativeDualClassOf_isQuotientMap hc A p) e he

theorem nativeDeRhamTranspose_apply (z : Z) (x : c.nativeDeRham hc A p) :
    c.nativeDeRhamTranspose hc A p e he z x = e x z := rfl

end ANNS.CousinData.Cocycle
