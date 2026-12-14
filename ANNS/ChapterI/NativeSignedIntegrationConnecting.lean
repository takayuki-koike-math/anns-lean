module

public import ANNS.ChapterI.NativeIntegrationCohomology
public import ANNS.ChapterI.NativeOpenSignedCurrentComparison

/-! # I.8.53: integration and the actual signed connecting map, in fixed dimension

The same native closed overlap form and its actual ordinary lifts give
both mathlib connecting classes. With ANNS's signed current differential,
the integral representatives agree without an extra scalar factor. All
complementary degrees, including target test degree zero, use the same
dimension and the same ordered basis family. The ambient flat bundle can
be nontrivial; all restrictions, lifts and exact sequences are proved.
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

local instance signedIntegrationModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance signedIntegrationModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance signedIntegrationModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance signedIntegrationFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance


local instance signedIntegrationOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedIntegrationOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedIntegrationOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedIntegrationPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance signedIntegrationPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

def signedClosedIntegration (U : Opens M) (p q : ℕ) (h : p+q=n)
    (a : NativeOpenFlat.cycles c hc A U p) :
    NativeOpenSignedCurrents.cycles A (c.nativeConnection hc A) n U q := by
  refine ⟨integration c hc A O K U p q h a.val,?_⟩
  cases q with
  | zero => trivial
  | succ q =>
    change CurrentSigns.sign n q • NativeOpenCurrents.d A (c.nativeConnection hc A) U q
      (integration c hc A O K U p (q+1) h a.val)=0
    rw [integration_d c hc A O K U p q (by omega),
      show NativeOpenFlat.d c hc A U p a.val=0 from a.property,map_zero]

theorem signedClosedIntegration_val (U : Opens M) (p q : ℕ) (h : p+q=n)
    (a : NativeOpenFlat.cycles c hc A U p) :
    (signedClosedIntegration c hc A O K U p q h a).val=integration c hc A O K U p q h a.val := rfl

variable (U V : Opens M)

theorem integration_signed_pair (p q : ℕ) (h : n=p+q+1)
    (b : Primal.Open.Space A U p × Primal.Open.Space A V p)
    (z : Primal.Open.Space A (U ⊔ V) (p+1))
    (hz : Primal.Open.diagonal A U V (p+1) z=NativeOpenFlat.pairD c hc A U V p b) :
    NativeOpenSignedCurrents.pairRestriction A U V q
      (integration c hc A O K (U ⊔ V) (p+1) q (by omega) z)=
        NativeOpenSignedCurrents.pairD A (c.nativeConnection hc A) n U V q
          (integration c hc A O K U p (q+1) (by omega) b.1,
           integration c hc A O K V p (q+1) (by omega) b.2) := by
  have hr : NativeOpenSignedCurrents.pairRestriction A U V q
      (integration c hc A O K (U ⊔ V) (p+1) q (by omega) z)=
        (integration c hc A O K U (p+1) q (by omega) (Primal.Open.diagonal A U V (p+1) z).1,
         integration c hc A O K V (p+1) q (by omega) (Primal.Open.diagonal A U V (p+1) z).2) :=
    Prod.ext (integration_restriction c hc A O K U (U ⊔ V) le_sup_left (p+1) q (by omega) z).symm
      (integration_restriction c hc A O K V (U ⊔ V) le_sup_right (p+1) q (by omega) z).symm
  rw [hr,hz]
  exact Prod.ext (integration_d c hc A O K U p q h b.1).symm
    (integration_d c hc A O K V p q h b.2).symm

theorem integration_signed_difference (p q : ℕ) (h : p+q=n)
    (b : Primal.Open.Space A U p × Primal.Open.Space A V p) :
    NativeOpenSignedCurrents.difference A U V q
      (integration c hc A O K U p q h b.1,integration c hc A O K V p q h b.2)=
        integration c hc A O K (U ⊓ V) p q h (Primal.Open.difference A U V p b) :=
  (NativeRegularCurrent.openCurrent_difference A (orderedBasis n p q h) volume O K U V b).symm

theorem connecting_signed_integration (p q : ℕ) (h : n=p+q+1)
    (a : NativeOpenFlat.cycles c hc A (U ⊓ V) p)
    (b : Primal.Open.Space A U p × Primal.Open.Space A V p)
    (z : NativeOpenFlat.cycles c hc A (U ⊔ V) (p+1))
    (hb : Primal.Open.difference A U V p b=a.val)
    (hz : Primal.Open.diagonal A U V (p+1) z.val=NativeOpenFlat.pairD c hc A U V p b) :
    (NativeOpenSignedCurrents.connecting A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U V q).hom
      (NativeOpenSignedCurrents.homologyClass A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n (U ⊓ V) (q+1)
          (signedClosedIntegration c hc A O K (U ⊓ V) p (q+1) (by omega) a))=
      NativeOpenSignedCurrents.homologyClass A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n (U ⊔ V) q
          (signedClosedIntegration c hc A O K (U ⊔ V) (p+1) q (by omega) z) := by
  apply NativeOpenSignedCurrents.connecting_homologyClass A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) n U V q _
    (integration c hc A O K U p (q+1) (by omega) b.1,
     integration c hc A O K V p (q+1) (by omega) b.2)
  · change NativeOpenSignedCurrents.difference A U V (q+1) _=
      integration c hc A O K (U ⊓ V) p (q+1) (by omega) a.val
    rw [integration_signed_difference,hb]
  · exact integration_signed_pair c hc A O K U V p q h b z.val hz

theorem exists_compatible_signed_representatives (p q : ℕ) (h : n=p+q+1)
    (a : NativeOpenFlat.cycles c hc A (U ⊓ V) p) :
    ∃ (b : Primal.Open.Space A U p × Primal.Open.Space A V p)
      (z : NativeOpenFlat.cycles c hc A (U ⊔ V) (p+1)),
      Primal.Open.difference A U V p b=a.val ∧
      Primal.Open.diagonal A U V (p+1) z.val=NativeOpenFlat.pairD c hc A U V p b ∧
      (NativeOpenFlat.connecting c hc A U V p).hom
        (NativeOpenFlat.homologyClass c hc A (U ⊓ V) p a)=
          NativeOpenFlat.homologyClass c hc A (U ⊔ V) (p+1) z ∧
      (NativeOpenSignedCurrents.connecting A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n U V q).hom
        (NativeOpenSignedCurrents.homologyClass A (c.nativeConnection hc A)
          (c.nativeConnection_parallel hc A) n (U ⊓ V) (q+1)
            (signedClosedIntegration c hc A O K (U ⊓ V) p (q+1) (by omega) a))=
        NativeOpenSignedCurrents.homologyClass A (c.nativeConnection hc A)
          (c.nativeConnection_parallel hc A) n (U ⊔ V) q
            (signedClosedIntegration c hc A O K (U ⊔ V) (p+1) q (by omega) z) := by
  obtain ⟨b,z,hb,hz⟩ := NativeOpenFlat.connecting_representatives c hc A U V p a
  exact ⟨b,z,hb,hz,NativeOpenFlat.connecting_homologyClass c hc A U V p a b z hb hz,
    connecting_signed_integration c hc A O K U V p q h a b z hb hz⟩

end ANNS.NativeFixedIntegration
