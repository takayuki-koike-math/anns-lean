import ANNS.ChapterII.LocalDRForgetCurrents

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


set_option backward.isDefEq.respectTransparency false in
-- No compactness assumption on the ambient manifold.
example (q : ℕ) (s : BundleConnection.Primal.Forms A q) :
    s ∈ Forms.compact A q ↔ IsCompact (closure {x | s.val x ≠ 0}) :=
  Forms.mem_compact A q s

-- Restrict the dual of the full space of smooth forms to compactly supported tests.
example (q : ℕ) : Function.Bijective (restrictionEquiv c hc A q) :=
  (restrictionEquiv c hc A q).bijective

-- II.3.73 and II.3.65. Forgetting support commutes with integration.
example (q p : ℕ) (h : q + p = n) (x : CompactDeRham c hc A q) :
    forgetCurrents c hc A K q (formula73 c hc A O K q x) =
      globalGeometricCohomologyMap c hc A O K q p h (forgetForms c hc A q x) :=
  forget_integration_apply c hc A O K q p h x

-- Detect whether the ordinary class underlying a compactly supported class vanishes.
example (q : ℕ) (x : (Hc M q).obj (flatSheaf c hc A)) :
    forgetForms c hc A q (example_3_73_forms c hc A q x) = 0 ↔
      (forgetSupport M q).app (flatSheaf c hc A) x = 0 := by
  rw [← forget_forms]
  exact (example_3_65_forms c hc A q).map_eq_zero_iff
