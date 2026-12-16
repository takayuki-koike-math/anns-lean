import ANNS.ChapterII.LocalDRCompactBaseIntegration
import ANNS.ChapterII.LocalDRLFCompare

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
    (L : CompactExhaustion M)

-- The actual signed transpose compares the two spaces of test forms.
example (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    (HomologicalComplex.homologyMap (changeGeometricMap c hc A K L) q).hom
        (formula85 c hc A O K q x) = formula85 c hc A O L q x := by
  rw [← changeExhaustion_eq_map,changeExhaustion_formula85]

variable [CompactSpace M]

-- No choice of a finite good cover is needed.
example (q p : ℕ) (h : q + p = n) :
    Function.Bijective (compactGeometricCohomologyMap c hc A O K q p h) :=
  compactBaseIntegration_bijective c hc A O K q p h

example (q p : ℕ) (h : q + p = n) (x : CompactDeRham c hc A q) :
    formula73 c hc A O K q x =
      compactGeometricCohomologyMap c hc A O L q p h (forgetForms c hc A q x) := by
  rw [Supported.formula73_independent c hc A O K L,formula73_compact c hc A O L q p h]
