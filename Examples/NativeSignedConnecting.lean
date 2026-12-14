module

import ANNS.ChapterI.NativeSignedIntegrationConnecting

/-! # Native integration agrees with mathlib's signed connecting class -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

open ANNS NativeFixedIntegration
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


example (U : Opens M) (p q : ℕ) (h : p+q=n)
    (a : NativeOpenFlat.cycles c hc A U p) :
    (signedClosedIntegration c hc A O K U p q h a).val=
      integration c hc A O K U p q h a.val := rfl

example (U : Opens M) :
    NativeOpenSignedCurrents.geometricComplex A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U=
        NativeOpenCurrents.geometricComplex A (c.nativeConnection hc A)
          (c.nativeConnection_parallel hc A) U n :=
  NativeOpenSignedCurrents.geometricComplex_eq A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) n U

-- The same ordinary lift z represents the connecting class after actual
-- intrinsic integration. The signed current differential removes the
-- extra unsigned scalar, also at target test degree zero.
example (U V : Opens M) (p q : ℕ) (h : n=p+q+1)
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
          (signedClosedIntegration c hc A O K (U ⊔ V) (p+1) q (by omega) z) :=
  connecting_signed_integration c hc A O K U V p q h a b z hb hz
