import ANNS.ChapterII.FrameGaugeFixed
import ANNS.ChapterII.FrameGaugeFormula

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open LocalDeRham NativeFixedIntegration
open scoped ContDiff Manifold
variable {J : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (c : CousinData.Cocycle J M (FlatLinearGroup.LinearGroup 1)) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

    (D : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin 1 → ℂ) (Bundle.Trivial M (Fin 1 → ℂ)))
    (s : (forms c hc A).Closed ⊤) (hs : ∀ x, Gauge.valAt c hc A s x ≠ 0)

-- A horizontal section need not have component 1 in the original charts.
example (x : M) :
    (Gauge.fromSection c hc A s hs).nativeEquiv hc x (Gauge.valAt c hc A s x) = 1 :=
  Gauge.fromSection_value c hc A s hs x

-- (86) evaluated in that frame, keeping the original transition functions.
example (q p : ℕ) (h : q + p = n) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    let g := Gauge.fromSection c hc A s hs
    Gauge.Tests.lf c hc A g D K n q
      (Gauge.formula86 c hc A O K g D q (Gauge.scalarH c hc A g D q x)) =
    globalGeometricCohomologyMap c hc A O K q p h x :=
  Gauge.formula86_integration c hc A O K (Gauge.fromSection c hc A s hs) D q p h x

-- With compact supports the corresponding current acts on all smooth tests.
example (q : ℕ) (x : CompactDeRham c hc A q) :
    let g := Gauge.fromSection c hc A s hs
    compactCurrentComparison c hc A q (Gauge.Tests.full c hc A g D n q
      (Gauge.formula73_scalar c hc A O K g D K q (Gauge.compactH c hc A g D K q x))) =
    (LocalDeRham.integration c hc A O K).inducedCompact q ((compactFormComparison c hc A q).symm x) :=
  Gauge.formula73_scalar_integration c hc A O K (Gauge.fromSection c hc A s hs) D K q x
