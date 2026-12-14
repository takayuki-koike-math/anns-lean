module

public import ANNS.ChapterI.NativeIntegrationNaturality
public import ANNS.ChapterI.NativeGeometricCurrentTotal

/-! # Intrinsic integration into one actual geometric current complex

All degrees use the original manifold integral and ordered basis. Above the
dimension the target is the genuine zero object. Both the connection square
and restriction naturality are proved, including the endpoint.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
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

local instance NativeGeometricIntegrationLocal1 (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance NativeGeometricIntegrationLocal2 (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance NativeGeometricIntegrationLocal3 (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance NativeGeometricIntegrationLocal4 (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance
local instance NativeGeometricIntegrationLocal5 (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance NativeGeometricIntegrationLocal6 (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

def geometricIntegration (U : Opens M) (p : ℕ) : Primal.Open.Space A U p →ₗ[ℂ]
    NativeGeometricCurrents.Space A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U p :=
  if hp : p≤n then
    (NativeGeometricCurrents.objectEquiv A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U (n-p) p (by omega)).symm.toLinearMap.comp
        (integration c hc A O K U p (n-p) (by omega))
  else 0

theorem geometricIntegration_object (U : Opens M) (p q : ℕ) (h : p+q=n)
    (α : Primal.Open.Space A U p) :
    NativeGeometricCurrents.objectEquiv A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U q p (by omega) (geometricIntegration c hc A O K U p α)=
        integration c hc A O K U p q h α := by
  have hq : q=n-p := by omega
  subst q
  rw [geometricIntegration,dite_eq_left (show p≤n by omega)]
  exact LinearEquiv.apply_symm_apply _ _

theorem geometricIntegration_d (U : Opens M) (p : ℕ) (α : Primal.Open.Space A U p) :
    geometricIntegration c hc A O K U (p+1) (NativeOpenFlat.d c hc A U p α)=
      NativeGeometricCurrents.d A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
        n U p (geometricIntegration c hc A O K U p α) := by
  by_cases hp : p+1≤n
  · let q := n-(p+1)
    have hq : q+p+1=n := by dsimp [q]; omega
    apply (NativeGeometricCurrents.objectEquiv A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U q (p+1 : ℕ) (by omega)).injective
    rw [geometricIntegration_object c hc A O K U (p+1) q (by omega),
      NativeGeometricCurrents.d_object A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n U q p hq,
      geometricIntegration_object c hc A O K U p (q+1) (by omega)]
    exact (integration_d c hc A O K U p q (by omega) α).symm
  · let := NativeGeometricCurrents.space_above A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U (p+1) (by omega)
    exact Subsingleton.elim _ _

theorem geometricIntegration_restriction (U V : Opens M) (hUV : U ≤ V) (p : ℕ)
    (α : Primal.Open.Space A V p) :
    geometricIntegration c hc A O K U p (Primal.Open.restriction A U V hUV α)=
      NativeGeometricCurrents.restriction A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n U V hUV p (geometricIntegration c hc A O K V p α) := by
  by_cases hp : p≤n
  · apply (NativeGeometricCurrents.objectEquiv A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U (n-p) p (by omega)).injective
    change _=NativeGeometricCurrents.objectEquiv A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U (n-p) p _
        ((NativeGeometricCurrents.restrictionMap A (c.nativeConnection hc A)
          (c.nativeConnection_parallel hc A) n U V hUV).f p (geometricIntegration c hc A O K V p α))
    rw [geometricIntegration_object c hc A O K U p (n-p) (by omega),
      NativeGeometricCurrents.restrictionMap_object,
      geometricIntegration_object c hc A O K V p (n-p) (by omega)]
    exact integration_restriction c hc A O K U V hUV p (n-p) (by omega) α
  · let := NativeGeometricCurrents.space_above A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U p (by omega)
    exact Subsingleton.elim _ _

end ANNS.NativeFixedIntegration
