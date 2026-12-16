import ANNS.ChapterII.FlatSequenceRepresentative
import ANNS.ChapterII.FlatSequenceCompactRepresentative

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open LocalDeRham LocalDeRham.LinearPull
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
attribute [local instance] primalCyclesGroup primalCyclesModule
set_option maxRecDepth 4096
attribute [local instance] OpenFlat.compactCyclesGroup OpenFlat.compactCyclesModule

/- Both outputs include the existence of the lift and the positive sign. -/
example (q : ℕ) (w : LinearPull.Closed he Z q) :
    ∃ (b : BundleConnection.Primal.Forms D q) (u : LinearPull.Closed hc A (q+1)),
      LinearPull.formMap Q hd he D Z q b = w.val ∧
      LinearPull.formMap P hc hd A D (q+1) u.val = FlatPrimalDeRham.d d hd D q b ∧
      boundaryLinear P hc hd A D Q he Z h q (FlatPrimalDeRham.classOf e he Z q w) =
        FlatPrimalDeRham.classOf c hc A (q+1) u  :=
  boundary_representative P hc hd A D Q he Z h q w

example (q : ℕ) (w : ClosedCompact he Z q) :
    ∃ (b : Forms.compact D q) (u : ClosedCompact hc A (q+1)),
      compactMap Q hd he D Z q b = w.val ∧
      compactMap P hc hd A D (q+1) u.val = compactD d hd D q b ∧
      compactBoundaryLinear P hc hd A D Q he Z h q (compactClass he Z q w) =
        compactClass hc A (q+1) u  :=
  compactBoundary_representative P hc hd A D Q he Z h q w
