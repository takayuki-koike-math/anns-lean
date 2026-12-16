import ANNS.ChapterII.FlatTransportEvaluation
import ANNS.ChapterII.FlatTransportRefinement
import ANNS.ChapterII.FlatTransportCech
import ANNS.ChapterII.FlatTransportFunctors

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
open LocalDeRham LocalDeRham.Change
open FunctionRegularity SheafModules BundleConnection.Primal FlatMaps
open Filter Topology
open scoped ContDiff Manifold
variable {J L B : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M B}
variable {n : ℕ} [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (P : Along c d id) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))
    (O : OrientedAtlasIntegral.OrientedCover A.chart)
    (O' : OrientedAtlasIntegral.OrientedCover D.chart) (K K' : CompactExhaustion M)

-- The refinement has no new gluing parameter.
example (S : c.Refinement L) (a : L) (x : M) (hx : x ∈ S.V a) :
    change c S.cocycle id (refinement hc S).val (S.index a) a x = 1 :=
  refinement_eq hc S a hx

-- Compare the two compactly supported resolutions for different chart systems.
example {R : Type} (T : Charts c d id R) (q : ℕ) (x : CompactDeRham c hc A q) :
    Change.compactCurrents (T.along hc hd continuous_id) hc hd A D O O' K K' q
        (formula73 c hc A O K q x) =
      formula73 d hd D O' K' q (Change.compactH (T.along hc hd continuous_id) hc hd A D q x) :=
  Change.compact_formula _ hc hd A D O O' K K' q x

-- Forget support before or after changing coefficients.
example (q : ℕ) (x : CompactGeometric c hc A q) :
    Change.ordinaryCurrents P hc hd A D O O' K K' q (forgetCurrents c hc A K q x) =
      forgetCurrents d hd D K' q (Change.compactCurrents P hc hd A D O O' K K' q x) :=
  Change.forget P hc hd A D O O' K K' q x

open OrderedCech
attribute [local instance] OrderedCech.has_ext

example (q : ℕ) (z : Comparison.Global (Parallel.sheaf c hc A) q) :
    Change.ordinaryH P hc hd A D q (example_3_83_cech c hc A q z) =
      example_3_83_cech d hd D q (Comparison.globalCoeff (Change.parallel P hc hd A D).hom q z) :=
  Change.global_cech P hc hd A D q z
