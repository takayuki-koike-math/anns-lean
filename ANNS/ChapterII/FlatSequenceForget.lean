module

public import ANNS.ChapterII.FlatSequenceOrdinary
public import ANNS.ChapterII.FlatSequenceCompact
public import ANNS.ChapterII.FlatSequenceDiscard

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Forgetting supports gives a morphism of the long exact coefficient sequences. -/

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

attribute [local instance] OpenFlat.compactCyclesGroup OpenFlat.compactCyclesModule
set_option maxRecDepth 4096

theorem forget_boundary (q : ℕ) (x : CompactDeRham e he Z q) :
    forgetForms c hc A (q+1) (compactBoundary P hc hd A D Q he Z h q x) =
      boundary P hc hd A D Q he Z h q (forgetForms e he Z q x) := by
  obtain ⟨z,rfl⟩ := (example_3_73_abelian e he Z q).surjective x
  rw [compactBoundary_comparison,← abelian_forget_forms,← abelian_forget_forms,boundary_comparison]
  exact congrArg (example_3_83 c hc A (q+1))
    (discard_boundary (Supports.compact M) (short_exact P hc hd A D Q he Z h) q z)

theorem forget_map (q : ℕ) (x : CompactDeRham c hc A q) :
    forgetForms d hd D q (mapCompact P hc hd A D q x) =
      map P hc hd A D q (forgetForms c hc A q x) :=
  (forget (f := 𝟙 M) P hc hd A D contMDiff_id isProperMap_id q x).symm

end ANNS.ChapterII.LocalDeRham.LinearPull
