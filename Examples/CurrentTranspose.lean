import ANNS.ChapterII.ParallelDualDiagrams
import ANNS.ChapterII.ParallelDualAbelian

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open LocalDeRham LocalDeRham.LinearPull
open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold

variable {J L B C : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M C}
    {n : ℕ}
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,(Fin n → ℝ)) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] [DistribMulAction C (Fin s → ℂ)]
    [SMulCommClass C ℂ (Fin s → ℂ)] [ContinuousSMul C (Fin s → ℂ)]
    (P : Rect.Hom c d id r s) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := (Fin n → ℝ)) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := (Fin n → ℝ)) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536

variable (O : OrientedAtlasIntegral.OrientedCover A.chart)
    (O' : OrientedAtlasIntegral.OrientedCover D.chart) (ho : SameOrientation hc hd A D)
    (K : CompactExhaustion M)
attribute [local instance] OpenFlat.compactCyclesGroup OpenFlat.compactCyclesModule

/- The same orientation can be described in different coordinate covers. -/
include ho in
example (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    current P hc hd A D K q (formula85 c hc A O K q x) =
      formula85 d hd D O' K q (LinearPull.map P hc hd A D q x) :=
  current_formula P hc hd A D O O' ho K q x

include ho in
example (L : CompactExhaustion M) (q : ℕ) (x : CompactDeRham c hc A q) :
    currentCompact P hc hd A D q (formula73 c hc A O K q x) =
      formula73 d hd D O' L q (mapCompact P hc hd A D q x) :=
  compact_current_formula P hc hd A D O O' ho K L q x

/- Restriction from full smooth tests to LF tests is independent of orientation. -/
example (q : ℕ) (t : CompactGeometric c hc A q) :
    forgetCurrents d hd D K q (currentCompact P hc hd A D q t) =
      current P hc hd A D K q (forgetCurrents c hc A K q t) :=
  forget_geometric P hc hd A D K q t
