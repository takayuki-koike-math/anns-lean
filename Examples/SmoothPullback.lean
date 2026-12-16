import ANNS.ChapterII.SmoothPullInverse
import ANNS.ChapterII.SmoothPullCech
import ANNS.ChapterII.SmoothPullForget

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open LocalDeRham
open FunctionRegularity SheafModules BundleConnection.Primal
open OrderedCech OrderedCech.Comparison.BaseMap
open scoped ContDiff Manifold

variable {J L B : Type} {M N : TopCat.{0}} [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L N B}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
    {r : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] {f : N ⟶ M} (P : FlatMaps.Along c d f)
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough

/- A parallel identification along a smooth map gives an actual inverse image. -/
example : (inv f).obj (Parallel.sheaf c hc A) ≅ Parallel.sheaf d hd D :=
  Pull.inverseImage P hc hd A D hf

/- Pullback in the colimit over all covers. No good-cover assumption. -/
example (q : ℕ) (z : Comparison.Global (Parallel.sheaf c hc A) q) :
    Pull.ordinaryH P hc hd A D hf q (example_3_83_cech c hc A q z) =
      example_3_83_cech d hd D q (pullGlobal f (Pull.parallel P hc hd A D hf) q z) :=
  Pull.global_cech P hc hd A D hf q z

/- Compact supports require control of inverse images of compact sets. -/
example (h : IsProperMap f) (q : ℕ)
    (x : (AbelianSupports.H (Supports.compact M) q).obj (Parallel.sheaf c hc A)) :
    Pull.compactH P hc hd A D hf h q (example_3_73_abelian c hc A q x) =
      example_3_73_abelian d hd D q
        (AbelianSupports.supportedPull f (AbelianSupports.pulls_compact f h)
          (Pull.parallel P hc hd A D hf) q x) :=
  Pull.compact P hc hd A D hf h q x

example (h : IsProperMap f) (q : ℕ) (x : CompactDeRham c hc A q) :
    Pull.ordinaryH P hc hd A D hf q (forgetForms c hc A q x) =
      forgetForms d hd D q (Pull.compactH P hc hd A D hf h q x) :=
  Pull.forget P hc hd A D hf h q x
