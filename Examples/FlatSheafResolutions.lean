import ANNS.ChapterII.LocalDRCechCurrents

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


-- II.3.65 (85). Test equality of de Rham classes by the original integration map.
example (q p : ℕ) (h : q + p = n) (x y : FlatPrimalDeRham.Cohomology c hc A q) :
    globalGeometricCohomologyMap c hc A O K q p h x =
      globalGeometricCohomologyMap c hc A O K q p h y ↔ x = y := by
  rw [← formula85_apply,← formula85_apply]
  exact (formula85 c hc A O K q).injective.eq_iff

-- Lift a prescribed geometric current class back through the sheaf of flat sections.
example (q : ℕ) (T : Geometric c hc A K q) :
    ∃! x : (H M q).obj (flatSheaf c hc A),
      formula85 c hc A O K q (example_3_65_forms c hc A q x) = T := by
  let e := (example_3_65_forms c hc A q).trans (formula85 c hc A O K q)
  exact ⟨e.symm T,e.apply_symm_apply T,fun _ hx ↦ e.injective (hx.trans (e.apply_symm_apply T).symm)⟩

open OrderedCech
attribute [local instance] has_ext

-- II.3.83. The Čech class may be given on any cover.
example {ι : Type} {U : ι → Opens M} (hu : iSup U = ⊤) (q p : ℕ) (h : q+p=n)
    (z : Comparison.Hc (Parallel.sheaf c hc A) U q) :
    example_3_83_currents c hc A O K q (Comparison.kappa _ q hu z) =
      globalGeometricCohomologyMap c hc A O K q p h
        (example_3_83_cech c hc A q (leg (Parallel.sheaf c hc A).obj q hu z)) := by
  rw [← example_3_83_chain,Comparison.global_apply]
