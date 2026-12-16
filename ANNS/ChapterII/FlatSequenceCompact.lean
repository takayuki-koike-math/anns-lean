module

public import ANNS.ChapterII.InfinityForms
public import ANNS.ChapterII.FlatSequenceShort
public import ANNS.ChapterII.FlatSequenceMap

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. The long exact sequence for compactly supported forms with parallel coefficients. -/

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
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] [DistribMulAction C (Fin s → ℂ)]
    [SMulCommClass C ℂ (Fin s → ℂ)] [ContinuousSMul C (Fin s → ℂ)]
    (P : Rect.Hom c d id r s) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
variable {K T : Type} [Group T] [TopologicalSpace T] {e : CousinData.Cocycle K M T}
    {t : ℕ} [DistribMulAction T (Fin t → ℂ)] [SMulCommClass T ℂ (Fin t → ℂ)]
    [ContinuousSMul T (Fin t → ℂ)]
    (Q : Rect.Hom d e id s t) (he : e.IsFlat)
    (Z : SmoothBundle.AdaptedCenters (E := E) (Fin t → ℂ) (e.NativeFiber (F := Fin t → ℂ) he))
    (h : FiberwiseExact P Q)

open SheafModules.AbelianSupports
attribute [local instance] OpenFlat.compactCyclesGroup OpenFlat.compactCyclesModule
set_option maxRecDepth 4096

/-- The connecting map for compactly supported de Rham cohomology. -/
def compactBoundary (q : ℕ) : CompactDeRham e he Z q →+ CompactDeRham c hc A (q+1) :=
  (example_3_73_abelian c hc A (q+1)).toAddMonoidHom.comp
    ((derivedBoundary (AbelianSupports.Γ (Supports.compact M))
      (short_exact P hc hd A D Q he Z h) q).hom.comp (example_3_73_abelian e he Z q).symm.toAddMonoidHom)

theorem compactBoundary_comparison (q : ℕ)
    (x : (AbelianSupports.H (Supports.compact M) q).obj (Parallel.sheaf e he Z)) :
    compactBoundary P hc hd A D Q he Z h q (example_3_73_abelian e he Z q x) =
      example_3_73_abelian c hc A (q+1)
        (derivedBoundary (AbelianSupports.Γ (Supports.compact M))
          (short_exact P hc hd A D Q he Z h) q x) :=
  congrArg (fun z ↦ example_3_73_abelian c hc A (q+1)
    (derivedBoundary (AbelianSupports.Γ (Supports.compact M)) (short_exact P hc hd A D Q he Z h) q z))
    ((example_3_73_abelian e he Z q).symm_apply_apply x)

theorem compact_exact (q : ℕ) :
    Function.Exact (mapCompact P hc hd A D q) (mapCompact Q hd he D Z q) ∧
    Function.Exact (mapCompact Q hd he D Z q) (compactBoundary P hc hd A D Q he Z h q) ∧
    Function.Exact (compactBoundary P hc hd A D Q he Z h q) (mapCompact P hc hd A D (q+1)) := by
  have hS := short_exact P hc hd A D Q he Z h
  obtain ⟨e₁,e₂,e₃⟩ := proposition_3_47_iii (AbelianSupports.Γ (Supports.compact M)) hS q
  have h₁ := abelian_exact e₁
  have h₂ := abelian_exact e₂
  have h₃ := abelian_exact e₃
  exact ⟨(transfer_exact (example_3_73_abelian c hc A q) (example_3_73_abelian d hd D q)
      (example_3_73_abelian e he Z q) (map_compact P hc hd A D q) (map_compact Q hd he D Z q)).mpr h₁,
    (transfer_exact (example_3_73_abelian d hd D q) (example_3_73_abelian e he Z q)
      (example_3_73_abelian c hc A (q+1)) (map_compact Q hd he D Z q)
      (compactBoundary_comparison P hc hd A D Q he Z h q)).mpr h₂,
    (transfer_exact (example_3_73_abelian e he Z q) (example_3_73_abelian c hc A (q+1))
      (example_3_73_abelian d hd D (q+1)) (compactBoundary_comparison P hc hd A D Q he Z h q)
      (map_compact P hc hd A D (q+1))).mpr h₃⟩

end ANNS.ChapterII.LocalDeRham.LinearPull
