module

public import ANNS.ChapterII.FlatSequenceTerm

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Compatibility of the three augmented de Rham complexes. -/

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


include h in
theorem formChain_zero :
    formChain P hc hd A D ≫ formChain Q hd he D Z = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  ext U z
  change term Q hd he D Z n U.unop (term P hc hd A D n U.unop z) = 0
  apply Open.ext Z
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  rw [term_eval _ _ _ _ _ _ hx,term_eval _ _ _ _ _ _ hx]
  exact (h.2.1 x).apply_apply_eq_zero _

def row : ShortComplex (CochainComplex (AbSheaf M) ℕ) :=
  ShortComplex.mk _ _ (formChain_zero P hc hd A D Q he Z h)

def augmented : sequence P hc hd A D Q he Z h ⟶ (ResolutionRow.columns (row P hc hd A D Q he Z h)).X 0 :=
  ShortComplex.homMk (formAug hc A) (formAug hd D) (formAug he Z)
    (formChain_aug P hc hd A D) (formChain_aug Q hd he D Z)

end ANNS.ChapterII.LocalDeRham.LinearPull
