module

public import ANNS.ChapterII.FlatSequenceRow
public import ANNS.ChapterII.LocalDRRealConnecting

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. The lift formula with any enlarging family of supports. -/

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

include h in
theorem family_lift (Φ : Supports M) (hΦ : Φ.Enlarges) (q : ℕ)
    (w : cycles ((forms e he Z).δs Φ) q) (b : (forms d hd D).Term Φ q)
    (hb : (alongId Q hd he D Z).onSupport (AbelianSupports.pulls_id Φ) q b = w.val)
    (u : cycles ((forms c hc A).δs Φ) (q+1))
    (hu : (alongId P hc hd A D).onSupport (AbelianSupports.pulls_id Φ) (q+1) u.val =
      (forms d hd D).δs Φ q b)
    (x : (AbelianSupports.H Φ q).obj (Parallel.sheaf e he Z))
    (hx : familyComparison (forms e he Z) (forms_primitives e he Z) (parallelIso e he Z) Φ hΦ q x =
      classOf ((forms e he Z).δs Φ) ((forms e he Z).sqs Φ) q w) :
    familyComparison (forms c hc A) (forms_primitives c hc A) (parallelIso c hc A) Φ hΦ (q+1)
      (derivedBoundary (AbelianSupports.Γ Φ) (short_exact P hc hd A D Q he Z h) q x) =
        classOf ((forms c hc A).δs Φ) ((forms c hc A).sqs Φ) (q+1) u := by
  rw [family_reindex] at hx ⊢
  refine compared_lift (K := row P hc hd A D Q he Z h) (T := AbelianSupports.Γ Φ)
    (short_exact P hc hd A D Q he Z h) (augmented P hc hd A D Q he Z h)
    (Realized.reindex (supportedResolution (forms c hc A) (forms_primitives c hc A) Φ hΦ) (parallelIso c hc A))
    (Realized.reindex (supportedResolution (forms d hd D) (forms_primitives d hd D) Φ hΦ) (parallelIso d hd D))
    (Realized.reindex (supportedResolution (forms e he Z) (forms_primitives e he Z) Φ hΦ) (parallelIso e he Z))
    ((forms c hc A).sqs Φ) (supportedModel (forms c hc A) Φ)
    ((forms d hd D).sqs Φ) (supportedModel (forms d hd D) Φ)
    ((forms e he Z).sqs Φ) (supportedModel (forms e he Z) Φ) q w b ?_ u ?_ x hx
  · exact (term_family Q hd he D Z Φ q b).trans
      (congrArg ((supportedModel (forms e he Z) Φ).hom.f q) hb)
  · exact (term_family P hc hd A D Φ (q+1) u.val).trans
      (congrArg ((supportedModel (forms d hd D) Φ).hom.f (q+1)) hu)

end ANNS.ChapterII.LocalDeRham.LinearPull
