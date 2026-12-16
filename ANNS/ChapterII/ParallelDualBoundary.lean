module

public import ANNS.ChapterII.ParallelDualOrdinaryExact
public import ANNS.ChapterII.ParallelDualCompactExact

/-! # ANNS II.3.65, II.3.73, II.3.83. Identification of both current connecting maps with the sheaf maps, and compatibility. -/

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
variable {K T : Type} [Group T] [TopologicalSpace T] {e : CousinData.Cocycle K M T}
    {t : ℕ} [DistribMulAction T (Fin t → ℂ)] [SMulCommClass T ℂ (Fin t → ℂ)]
    [ContinuousSMul T (Fin t → ℂ)]
    (Q : Rect.Hom d e id s t) (he : e.IsFlat)
    (Z : SmoothBundle.AdaptedCenters (E := (Fin n → ℝ)) (Fin t → ℂ) (e.NativeFiber (F := Fin t → ℂ) he))
    (h : FiberwiseExact P Q)
    (O : OrientedAtlasIntegral.OrientedCover A.chart)
    (O' : OrientedAtlasIntegral.OrientedCover D.chart)
    (O'' : OrientedAtlasIntegral.OrientedCover Z.chart)
    (ho : SameOrientation hc hd A D) (ho' : SameOrientation hd he D Z)
    (R : CompactExhaustion M)
attribute [local instance] primalCyclesGroup primalCyclesModule
attribute [local instance] OpenFlat.compactCyclesGroup OpenFlat.compactCyclesModule
set_option maxRecDepth 4096
attribute [local instance] currentInst1 currentInst2 currentInst3 currentInst4 currentInst5 currentInst6 currentInst7 currentInst8 currentInst9 currentInst10 currentInst11 currentInst12 currentInst13 currentInst14 currentInst15 currentInst16 currentInst17 currentInst18



theorem current_boundary_sheaf (q : ℕ) (x : Comparison.Hs (Parallel.sheaf e he Z) q) :
    currentBoundary P hc hd A D Q he Z h O O'' R q (example_3_83_currents e he Z O'' R q x) =
      example_3_83_currents c hc A O R (q+1)
        (Comparison.connectingS (short_exact P hc hd A D Q he Z h) q x) := by
  rw [example_3_83_current_compare,example_3_83_current_compare,current_boundary,boundary_comparison]

theorem compact_current_boundary_sheaf (q : ℕ)
    (x : (AbelianSupports.H (Supports.compact M) q).obj (Parallel.sheaf e he Z)) :
    compactCurrentBoundary P hc hd A D Q he Z h O O'' R q
        (example_3_73_abelian_currents e he Z O'' R q x) =
      example_3_73_abelian_currents c hc A O R (q+1)
        (derivedBoundary (AbelianSupports.Γ (Supports.compact M))
          (short_exact P hc hd A D Q he Z h) q x) := by
  rw [abelian_integration,abelian_integration,compact_current_boundary,compactBoundary_comparison]

theorem current_boundary_forget (q : ℕ) (x : CompactGeometric e he Z q) :
    forgetCurrents c hc A R (q+1) (compactCurrentBoundary P hc hd A D Q he Z h O O'' R q x) =
      currentBoundary P hc hd A D Q he Z h O O'' R q (forgetCurrents e he Z R q x) := by
  obtain ⟨y,rfl⟩ := (formula73 e he Z O'' R q).surjective x
  rw [compact_current_boundary,forget_integration,forget_integration,current_boundary,forget_boundary]

end ANNS.ChapterII.LocalDeRham.LinearPull
