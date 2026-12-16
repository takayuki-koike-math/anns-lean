module

public import ANNS.ChapterII.FlatSequenceCompactCycle
public import ANNS.ChapterII.FlatSequenceDifferentiate

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Lift and differentiate with genuine compact supports. -/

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


abbrev compactMap (q : ℕ) := compactForms (f := 𝟙 M) P hc hd A D contMDiff_id isProperMap_id q

/-- The same positive sign with all three forms compactly supported. -/
theorem compactBoundary_d (q : ℕ) (w : ClosedCompact he Z q) (b : Forms.compact D q)
    (hb : compactMap Q hd he D Z q b = w.val)
    (u : ClosedCompact hc A (q+1)) (hu : compactMap P hc hd A D (q+1) u.val = compactD d hd D q b) :
    compactBoundaryLinear P hc hd A D Q he Z h q (compactClass he Z q w) =
      compactClass hc A (q+1) u := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let hΦ := Supports.compact_enlarges (X := M)
  obtain ⟨x,hx⟩ := (example_3_73_abelian e he Z q).surjective (compactClass he Z q w)
  change compactBoundary P hc hd A D Q he Z h q _ = _
  rw [← hx,compactBoundary_comparison]
  apply (compact_comparison hc A hΦ (q+1) _ u).mpr
  refine family_lift P hc hd A D Q he Z h _ hΦ q (asCompact he Z w)
    ((Forms.compactEquiv D q).symm b) ?_ (asCompact hc A u) ?_ x
      ((compact_comparison he Z hΦ q x w).mp hx)
  · exact congrArg (Forms.compactEquiv Z q).symm hb
  · exact congrArg (Forms.compactEquiv D (q+1)).symm hu

end ANNS.ChapterII.LocalDeRham.LinearPull
