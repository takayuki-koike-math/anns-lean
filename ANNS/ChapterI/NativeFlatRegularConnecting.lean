module

public import ANNS.ChapterI.NativeFlatRegularConnection

/-! # I.8.53: integration commutes with the actual connecting classes

This works on general manifolds with a genuine nontrivial flat bundle.
The two connecting maps are the previously constructed mathlib maps;
their representatives are related by intrinsic integration. The unsigned
test-degree convention contributes the explicitly proved (-1)^(p+1).
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFlatIntegration
open BundleConnection Primal

variable {ι M G : Type*} {p q : ℕ} [TopologicalSpace M]
    [ChartedSpace (ExteriorFormalAdjoint.Space p q) M]
    [IsManifold 𝓘(ℝ,ExteriorFormalAdjoint.Space p q) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := ExteriorFormalAdjoint.Space p q)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := ExteriorFormalAdjoint.Space p q) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := ExteriorFormalAdjoint.Space p q) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := ExteriorFormalAdjoint.Space p q) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := ExteriorFormalAdjoint.Space p q)
      (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance

variable (U V : Opens M)

theorem integration_connecting_pair
    (b : Primal.Open.Space A U p × Primal.Open.Space A V p)
    (z : Primal.Open.Space A (U ⊔ V) (p+1))
    (hz : Primal.Open.diagonal A U V (p+1) z=NativeOpenFlat.pairD c hc A U V p b) :
    NativeOpenCurrents.pairRestriction A U V q
      ((-1 : ℂ)^(p+1) • integration c hc A O K (leftBasis p q) (U ⊔ V) z)=
        NativeOpenCurrents.pairD A (c.nativeConnection hc A) U V q
          (integration c hc A O K (rightBasis p q) U b.1,
           integration c hc A O K (rightBasis p q) V b.2) := by
  rw [map_smul,integration_pairRestriction,hz]
  exact Prod.ext (integration_unsigned_d c hc A O K U b.1).symm
    (integration_unsigned_d c hc A O K V b.2).symm

def connectingIntegration
    (b : Primal.Open.Space A U p × Primal.Open.Space A V p)
    (z : NativeOpenFlat.cycles c hc A (U ⊔ V) (p+1))
    (hz : Primal.Open.diagonal A U V (p+1) z.val=NativeOpenFlat.pairD c hc A U V p b) :
    NativeOpenCurrents.cycles A (c.nativeConnection hc A) (U ⊔ V) q := by
  refine ⟨(-1 : ℂ)^(p+1) • integration c hc A O K (leftBasis p q) (U ⊔ V) z.val,?_⟩
  exact NativeOpenCurrents.connecting_cycle A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U V q
    (integration c hc A O K (rightBasis p q) U b.1,integration c hc A O K (rightBasis p q) V b.2)
    _ (integration_connecting_pair c hc A O K U V b z.val hz)

theorem connecting_integration
    (a : NativeOpenFlat.cycles c hc A (U ⊓ V) p)
    (b : Primal.Open.Space A U p × Primal.Open.Space A V p)
    (z : NativeOpenFlat.cycles c hc A (U ⊔ V) (p+1))
    (hb : Primal.Open.difference A U V p b=a.val)
    (hz : Primal.Open.diagonal A U V (p+1) z.val=NativeOpenFlat.pairD c hc A U V p b) :
    (NativeOpenCurrents.connecting A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U V q).hom
      (NativeOpenCurrents.homologyClass A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
        (U ⊓ V) (q+1) (closedIntegration c hc A O K (U ⊓ V) a))=
      NativeOpenCurrents.homologyClass A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
        (U ⊔ V) q (connectingIntegration c hc A O K U V b z hz) := by
  apply NativeOpenCurrents.connecting_homologyClass A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) U V q _
    (integration c hc A O K (rightBasis p q) U b.1,integration c hc A O K (rightBasis p q) V b.2)
  · change NativeOpenCurrents.difference A U V (q+1) _=integration c hc A O K _ (U ⊓ V) a.val
    rw [integration_difference,hb]
  · exact integration_connecting_pair c hc A O K U V b z.val hz

theorem exists_compatible_connecting_representatives
    (a : NativeOpenFlat.cycles c hc A (U ⊓ V) p) :
    ∃ (b : Primal.Open.Space A U p × Primal.Open.Space A V p)
      (z : NativeOpenFlat.cycles c hc A (U ⊔ V) (p+1))
      (hz : Primal.Open.diagonal A U V (p+1) z.val=NativeOpenFlat.pairD c hc A U V p b),
      Primal.Open.difference A U V p b=a.val ∧
      (NativeOpenFlat.connecting c hc A U V p).hom (NativeOpenFlat.homologyClass c hc A (U ⊓ V) p a)=
        NativeOpenFlat.homologyClass c hc A (U ⊔ V) (p+1) z ∧
      (NativeOpenCurrents.connecting A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U V q).hom
        (NativeOpenCurrents.homologyClass A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
          (U ⊓ V) (q+1) (closedIntegration c hc A O K (U ⊓ V) a))=
        NativeOpenCurrents.homologyClass A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
          (U ⊔ V) q (connectingIntegration c hc A O K U V b z hz) := by
  obtain ⟨b,z,hb,hz⟩ := NativeOpenFlat.connecting_representatives c hc A U V p a
  exact ⟨b,z,hz,hb,NativeOpenFlat.connecting_homologyClass c hc A U V p a b z hb hz,
    connecting_integration c hc A O K U V a b z hb hz⟩

end ANNS.NativeFlatIntegration
