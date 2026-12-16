module

public import ANNS.ChapterII.FlatSequenceSectionEquivs
public import ANNS.ChapterII.FlatSequenceCompactDifferentiate

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Exactness on the native de Rham spaces, including compact supports. -/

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
open Realized NonnegativeCohomology ResolutionCycles
set_option maxRecDepth 4096


include h
theorem form_short (n : ℕ) :
    Short (formMap P hc hd A D n) (formMap Q hd he D Z n) :=
  transfer_degree (global_rows P hc hd A D Q he Z h) n
    (formMap P hc hd A D n) (formMap Q hd he D Z n)
    (asGlobal hc A n) (asGlobal hd D n) (asGlobal he Z n)
    (fun z ↦ term_global P hc hd A D n ((Open.globalEquiv A n).symm z))
    (fun z ↦ term_global Q hd he D Z n ((Open.globalEquiv D n).symm z))

theorem family_short (Φ : Supports M) (hΦ : Φ.Enlarges) (n : ℕ) :
    Short ((alongId P hc hd A D).onSupport (AbelianSupports.pulls_id Φ) n)
      ((alongId Q hd he D Z).onSupport (AbelianSupports.pulls_id Φ) n) :=
  transfer_degree (supported_rows P hc hd A D Q he Z h Φ hΦ) n
    ((alongId P hc hd A D).onSupport (AbelianSupports.pulls_id Φ) n)
    ((alongId Q hd he D Z).onSupport (AbelianSupports.pulls_id Φ) n)
    (asFamily hc A Φ n) (asFamily hd D Φ n) (asFamily he Z Φ n)
    (term_family P hc hd A D Φ n) (term_family Q hd he D Z Φ n)

theorem compact_short (n : ℕ) :
    Short (compactMap P hc hd A D n) (compactMap Q hd he D Z n) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  exact transfer_degree (supported_rows P hc hd A D Q he Z h (Supports.compact M)
    Supports.compact_enlarges) n (compactMap P hc hd A D n) (compactMap Q hd he D Z n)
    (asSupported hc A n) (asSupported hd D n) (asSupported he Z n)
    (fun z ↦ term_family P hc hd A D (Supports.compact M) n ((Forms.compactEquiv A n).symm z))
    (fun z ↦ term_family Q hd he D Z (Supports.compact M) n ((Forms.compactEquiv D n).symm z))

end ANNS.ChapterII.LocalDeRham.LinearPull
