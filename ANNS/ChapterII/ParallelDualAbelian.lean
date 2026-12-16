module

public import ANNS.ChapterII.ParallelDualCompact
public import ANNS.ChapterII.ParallelDualOrdinary
public import ANNS.ChapterII.LocalDRAbelianCurrents
public import ANNS.ChapterII.ParallelDualGeometric

/-! # ANNS II.3.65, II.3.73, II.3.83. Both signed current comparisons respect coefficient morphisms and the map forgetting supports. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal
open OrderedCech OrderedCech.Comparison.BaseMap
open TopCat.Presheaf
open scoped ContDiff Manifold
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough ANNS.ChapterII.sections_additive lemma_3_69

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
open Bundle BundleConnection
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536

open FlatBundleCurrents ContinuousDualComplex
local notation "ΓA" => c.nativeConnection hc A
local notation "ΓD" => d.nativeConnection hd D
local notation "hΓA" => c.nativeConnection_parallel hc A
local notation "hΓD" => d.nativeConnection_parallel hd D

attribute [local instance] currentInst1 currentInst2 currentInst3 currentInst4 currentInst5 currentInst6 currentInst7 currentInst8 currentInst9 currentInst10 currentInst11 currentInst12 currentInst13 currentInst14 currentInst15 currentInst16 currentInst17 currentInst18
open MeasureTheory NativeFixedIntegration
variable (O : OrientedAtlasIntegral.OrientedCover A.chart)
    (O' : OrientedAtlasIntegral.OrientedCover D.chart) (ho : SameOrientation hc hd A D)
    (K : CompactExhaustion M)
attribute [local instance] OpenFlat.compactCyclesGroup OpenFlat.compactCyclesModule



include ho
theorem current_ordinary (q : ℕ) (x : Comparison.Hs (Parallel.sheaf c hc A) q) :
    current P hc hd A D K q (example_3_83_currents c hc A O K q x) =
      example_3_83_currents d hd D O' K q
        (Sheaf.H.map (coefficient P hc hd A D) q x) := by
  rw [example_3_83_current_compare,example_3_83_current_compare,
    current_formula P hc hd A D O O' ho K,map_ordinary]

theorem current_compact (L : CompactExhaustion M) (q : ℕ)
    (x : (AbelianSupports.H (Supports.compact M) q).obj (Parallel.sheaf c hc A)) :
    currentCompact P hc hd A D q (example_3_73_abelian_currents c hc A O K q x) =
      example_3_73_abelian_currents d hd D O' L q
        ((AbelianSupports.H (Supports.compact M) q).map (coefficient P hc hd A D) x) := by
  rw [abelian_integration,abelian_integration,
    compact_current_formula P hc hd A D O O' ho K L,map_compact]

end ANNS.ChapterII.LocalDeRham.LinearPull
