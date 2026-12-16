import ANNS.ChapterII.LocalDRIntegrationIndependent
import ANNS.ChapterII.LocalDRCurrentUnique

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open LocalDeRham NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

-- Evaluate the current on any smooth test. Only α needs compact support.
example (q p : ℕ) (h : q + p = n) (α : Forms.compact A q)
    (η : BundleConnection.Forms A p) :
    Supported.current c hc A O K q p h α η =
      A.coefficientCover.formIntegral (orderedBasis n q p h) α.val.val
        ((A.formCover (Fin p)).glue η) volume O (Supported.support c hc A q α) :=
  Supported.integral c hc A O K q p h α η

-- Integration neither shrinks nor enlarges the closed support.
example (q : ℕ) (α : Forms.compact A q) :
    (currentWeights c hc A q).support
      (restrictionEquiv c hc A q (Supported.integrate c hc A O K q α)).val =
    closure {x | α.val.val x ≠ 0} :=
  Supported.support_current c hc A O K q α

-- Compute (II.3.73) on a cycle without transporting through sheaf cohomology.
example (q : ℕ) (z : Supported.cycles c hc A q) :
    formula73 c hc A O K q (Supported.classOf c hc A q z) =
      IntegerCochain.homologyClass (fullComplex c hc A) q
        (Supported.integrateCycle c hc A O K q z) :=
  Supported.formula73_representative c hc A O K q z

example (L : CompactExhaustion M) (q : ℕ) :
    formula73 c hc A O K q = formula73 c hc A O L q :=
  Supported.formula73_independent c hc A O K L q
