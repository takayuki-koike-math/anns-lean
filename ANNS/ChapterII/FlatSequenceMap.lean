module

public import ANNS.ChapterII.FlatSequenceIdentity

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. The coefficient action on de Rham cohomology is the actual map of the sheaf sequence. -/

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

open SheafModules.AbelianSupports

def map (q : ℕ) := ordinaryH (f := 𝟙 M) P hc hd A D contMDiff_id q
def mapCompact (q : ℕ) := compactH (f := 𝟙 M) P hc hd A D contMDiff_id isProperMap_id q

theorem map_ordinary (q : ℕ) (x : Comparison.Hs (Parallel.sheaf c hc A) q) :
    map P hc hd A D q (example_3_83 c hc A q x) =
      example_3_83 d hd D q (Sheaf.H.map (coefficient P hc hd A D) q x) := by
  unfold map
  rw [ordinary,← underlying_arrow]
  exact congrArg (example_3_83 d hd D q) (pullSheaf_map (coefficient P hc hd A D) q x)

theorem map_compact (q : ℕ)
    (x : (AbelianSupports.H (Supports.compact M) q).obj (Parallel.sheaf c hc A)) :
    mapCompact P hc hd A D q (example_3_73_abelian c hc A q x) =
      example_3_73_abelian d hd D q
        ((AbelianSupports.H (Supports.compact M) q).map (coefficient P hc hd A D) x) := by
  unfold mapCompact
  rw [compact,← underlying_arrow]
  exact congrArg (example_3_73_abelian d hd D q) (ConcreteCategory.congr_hom
    (supportedPull_map (coefficient P hc hd A D) q (Supports.compact M)) x)

omit [T2Space M] [SigmaCompactSpace M] in
theorem map_forms (q : ℕ) (η : BundleConnection.Primal.Forms A q)
    (x : M) (v : Fin q → TangentSpace 𝓘(ℝ,E) x) :
    (globalForms (f := 𝟙 M) P hc hd A D contMDiff_id q η).val x v =
      P.val x (show Fin r → ℂ from η.val x v) := by
  rw [globalForms_apply]
  change P.val x (show Fin r → ℂ from η.val x (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) id x ∘ v)) = _
  rw [mfderiv_id]
  rfl

end ANNS.ChapterII.LocalDeRham.LinearPull
