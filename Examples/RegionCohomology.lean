import ANNS.ChapterII.RelativeTestSheaf
import ANNS.ChapterII.RelativeCylinderClass

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open LocalDeRham LocalDeRham.Relative SheafModules SheafModules.CompactMV
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

    {U V : Opens M}

-- The two Chapter I descriptions both apply to every open subset.
example (U : Opens M) (q : ℕ) :
    testH c hc A U q ≃ₗ[ℂ] FlatCylinder.CompactH c hc A U q :=
  (fromTests c hc A U q).trans (primal c hc A U q)

-- The comparison respects extension by zero on actual supported tests.
example (i : U ≤ V) (q : ℕ) (x : (groups (Coeff M) U q).obj (flatSheaf c hc A)) :
    sheafTests c hc A V q (extendH (Coeff M) (flatSheaf c hc A) i q x) =
      extendTests c hc A i q (sheafTests c hc A U q x) :=
  sheafTests_extend c hc A i q x

-- Changing from the anti-diagonal and sum to the diagonal and difference
-- preserves the boundary with this choice of the two orders.
example [LocallyCompactSpace M] (h : U ⊔ V = ⊤) (q : ℕ)
    (x : (groups (Coeff M) (U ⊔ V) q).obj (flatSheaf c hc A)) :
    sheafTests c hc A (U ⊓ V) (q+1)
      (CompactMV.boundary (Coeff M) (flatSheaf c hc A) h q
        (extendH (Coeff M) (flatSheaf c hc A) le_top q x)) =
    testBoundary c hc A U V q (sheafTests c hc A (U ⊔ V) q x) :=
  sheafTests_boundary c hc A h q x

-- I.8.46 on the sheaf side. This equivalence works without an orientation.
example (q : ℕ) : Function.Bijective (suspension c hc A q) :=
  (suspension c hc A q).bijective
