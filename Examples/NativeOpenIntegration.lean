module

import ANNS.ChapterI.NativeFlatRegularConnecting

/-! # I.8.53: integration commutes with the actual connecting classes

This works on general manifolds with a genuine nontrivial flat bundle.
The two connecting maps are the previously constructed mathlib maps;
their representatives are related by intrinsic integration. The unsigned
test-degree convention contributes the explicitly proved (-1)^(p+1).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

open ANNS
open ANNS.NativeFlatIntegration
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

-- The integral uses the actual nontrivial bundle, actual compact test support,
-- and the connection constructed from c. No global extension of a is assumed.
example (a : Primal.Open.Space A U p) :
    (-1 : ℂ)^(p+1) • NativeOpenCurrents.d A (c.nativeConnection hc A) U q
        (integration c hc A O K (rightBasis p q) U a)=
      integration c hc A O K (leftBasis p q) U (NativeOpenFlat.d c hc A U p a) :=
  integration_d c hc A O K U a

-- This is the actual mathlib Mayer-Vietoris sequence, without an exactness input.
example : (NativeOpenFlat.shortComplex c hc A U V).ShortExact :=
  NativeOpenFlat.shortComplex_shortExact c hc A U V

-- Both connecting representatives are produced, including the zero test-degree endpoint.
#check ANNS.NativeFlatIntegration.exists_compatible_connecting_representatives
#check ANNS.NativeRegularCurrent.openCurrent_change_exhaustion
#check ANNS.NativeRegularCurrent.openCurrent_apply
