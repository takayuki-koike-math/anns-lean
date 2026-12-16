module

public import ANNS.ChapterII.FlatSequenceCompactScalars
public import ANNS.ChapterII.FlatSequenceCompact

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. The connecting map with compact supports is complex linear. -/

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

theorem compactBoundary_scalar (k : ℂ) (q : ℕ) (x : CompactDeRham e he Z q) :
    compactBoundary P hc hd A D Q he Z h q (k • x) = k • compactBoundary P hc hd A D Q he Z h q x := by
  rw [← mapCompact_scale he Z k q x,← mapCompact_scale hc A k (q+1)]
  obtain ⟨z,rfl⟩ := (example_3_73_abelian e he Z q).surjective x
  rw [map_compact,compactBoundary_comparison,compactBoundary_comparison,map_compact]
  have w := short_exact P hc hd A D Q he Z h
  let u : sequence P hc hd A D Q he Z h ⟶ sequence P hc hd A D Q he Z h :=
    ShortComplex.homMk (coefficient (scale hc k) hc hc A A)
      (coefficient (scale hd k) hd hd D D) (coefficient (scale he k) he he Z Z)
      (coefficient_scale P hc hd A D k).symm (coefficient_scale Q hd he D Z k).symm
  have j := proposition_3_47_iii_naturality (AbelianSupports.Γ (Supports.compact M)) w w u q
  exact congrArg (example_3_73_abelian c hc A (q+1)) (ConcreteCategory.congr_hom j z).symm

def compactBoundaryLinear (q : ℕ) :
    CompactDeRham e he Z q →ₗ[ℂ] CompactDeRham c hc A (q+1) where
  toAddHom := (compactBoundary P hc hd A D Q he Z h q).toAddHom
  map_smul' k x := compactBoundary_scalar P hc hd A D Q he Z h k q x

end ANNS.ChapterII.LocalDeRham.LinearPull
