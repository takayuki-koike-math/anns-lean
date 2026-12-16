module

public import ANNS.ChapterII.FlatSequenceRow
public import ANNS.ChapterII.LocalDRRealConnecting

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Lift a closed form in the quotient bundle and compute the ordinary cohomology boundary. -/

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
theorem ordinary_lift (q : ℕ) (w : cycles (forms e he Z).δ q)
    (b : Open.Space D ⊤ q) (hb : term Q hd he D Z q ⊤ b = w.val)
    (u : cycles (forms c hc A).δ (q+1))
    (hu : term P hc hd A D (q+1) ⊤ u.val = (forms d hd D).δ q b)
    (x : Comparison.Hs (Parallel.sheaf e he Z) q)
    (hx : extComparison (forms e he Z) (forms_primitives e he Z) (parallelIso e he Z) q x =
      classOf (forms e he Z).δ (forms e he Z).sq q w) :
    extComparison (forms c hc A) (forms_primitives c hc A) (parallelIso c hc A) (q+1)
      (Comparison.connectingS (short_exact P hc hd A D Q he Z h) q x) =
        classOf (forms c hc A).δ (forms c hc A).sq (q+1) u := by
  let g := (AbelianSupports.toExt M q).app (Parallel.sheaf e he Z)
  obtain ⟨z,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective g.hom).mp inferInstance).2 x
  have heq := AbelianSupports.ext_boundary (short_exact P hc hd A D Q he Z h) q z
  change extComparison _ _ _ _ ((AbelianSupports.toExt M q).hom.app (Parallel.sheaf e he Z) z) = _ at hx
  rw [ext_reindex] at hx
  refine (congrArg (extComparison (forms c hc A) (forms_primitives c hc A)
    (parallelIso c hc A) (q+1)) heq.symm).trans ?_
  refine (ext_reindex (forms c hc A) (forms_primitives c hc A) (parallelIso c hc A) (q+1)
    (derivedBoundary (allSections M) (short_exact P hc hd A D Q he Z h) q z)).trans ?_
  refine compared_lift (K := row P hc hd A D Q he Z h) (T := allSections M)
    (short_exact P hc hd A D Q he Z h) (augmented P hc hd A D Q he Z h)
    (Realized.reindex (ordinaryResolution (forms c hc A) (forms_primitives c hc A)) (parallelIso c hc A))
    (Realized.reindex (ordinaryResolution (forms d hd D) (forms_primitives d hd D)) (parallelIso d hd D))
    (Realized.reindex (ordinaryResolution (forms e he Z) (forms_primitives e he Z)) (parallelIso e he Z))
    (forms c hc A).sq (ordinaryModel (forms c hc A))
    (forms d hd D).sq (ordinaryModel (forms d hd D))
    (forms e he Z).sq (ordinaryModel (forms e he Z)) q w b ?_ u ?_ z hx
  · exact (term_global Q hd he D Z q b).trans
      (congrArg ((ordinaryModel (forms e he Z)).hom.f q) hb)
  · exact (term_global P hc hd A D (q+1) u.val).trans
      (congrArg ((ordinaryModel (forms d hd D)).hom.f (q+1)) hu)

end ANNS.ChapterII.LocalDeRham.LinearPull
