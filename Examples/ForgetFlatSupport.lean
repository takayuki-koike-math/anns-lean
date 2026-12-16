import ANNS.ChapterII.FrameGaugeCommutation
import ANNS.ChapterII.FrameGaugeFixed

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

section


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

-- Literal restriction of currents computes the map induced by Γc → Γ.
example (q : ℕ) (x : CompactGeometric c hc A q) :
    forgetCurrents c hc A K q x =
      (HomologicalComplex.homologyMap (forgetGeometricMap c hc A K) q).hom x :=
  forgetCurrents_eq_map c hc A K q x

end

open LocalDeRham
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
    (L : CompactExhaustion M)

-- A global parallel section trivializes the line. Forgetting support
-- before taking periods gives the very same ordinary current class.
example (q : ℕ) (x : ManifoldCompactDeRham.Cohomology D L q) :
    let g := Gauge.fromSection c hc A s hs
    ScalarRestriction.forget D K n q (Gauge.formula73_scalar c hc A O K g D L q x) =
      Gauge.formula86_currents c hc A O K g D q (SmoothSingular.ordinaryPeriodCohomology D q
        (ManifoldCompactDeRham.forget D L q x)) :=
  Gauge.forget_formula_period c hc A O K (Gauge.fromSection c hc A s hs) D L q x
