import ANNS.ChapterII.OpenMVSignedSequence

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
open LocalDeRham LocalDeRham.OpenFlat NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

open Diagram
set_option maxRecDepth 4096
variable {U V W : Opens M}

-- II.3.67 and I.8.53. The class of the glued differential has the positive sign.
example (e : U ⊔ V = ⊤) (p : ℕ) (x : SheafH c hc A (U ⊓ V) p) :
    whole c hc A (U ⊔ V) e (p+1) (localConnecting e p x) =
      NativeOpenFlat.connectingOnQuotients c hc A U V p (localForms c hc A (U ⊓ V) p x) :=
  forms_connecting c hc A e p x

-- In complementary degrees the same sheaf boundary acts on signed currents.
example (e : U ⊔ V = ⊤) (p q : ℕ) (hp : n = p+q+1) (x : SheafH c hc A (U ⊓ V) p) :
    signedWhole c hc A O K (U ⊔ V) e (p+1) q (by omega) (localConnecting e p x) =
      NativeOpenSignedCurrents.connectingOnQuotients A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n U V q
        (signed c hc A O K (U ⊓ V) p (q+1) (by omega) x) :=
  signed_connecting c hc A O K e p q hp x

-- Integration detects equality on every open, in all degrees.
example (W : Opens M) (p : ℕ) (x y : NativeOpenFlat.Cohomology c hc A W p) :
    integrationNonnegativeCohomology c hc A O K W p x =
      integrationNonnegativeCohomology c hc A O K W p y ↔ x = y :=
  (integration_open c hc A O K W p).injective.eq_iff
