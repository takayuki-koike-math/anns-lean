import ANNS.ChapterII.FlatSequenceForget
import ANNS.ChapterII.FlatSequenceCech
import ANNS.ChapterII.FlatSequenceLinearBoundary
import ANNS.ChapterII.FlatSequenceCompactLinearBoundary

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
attribute [local instance] OpenFlat.compactCyclesGroup OpenFlat.compactCyclesModule
set_option maxRecDepth 4096

/- The hypothesis h only tests the two maps on the fibers. -/
example : (sequence P hc hd A D Q he Z h).ShortExact :=
  short_exact P hc hd A D Q he Z h

example (q : ℕ) :
    Function.Exact (LinearPull.map Q hd he D Z q) (boundaryLinear P hc hd A D Q he Z h q) :=
  (ordinary_exact P hc hd A D Q he Z h q).2.1

example (q : ℕ) :
    Function.Exact (compactBoundaryLinear P hc hd A D Q he Z h q) (mapCompact P hc hd A D (q+1)) :=
  (compact_exact P hc hd A D Q he Z h q).2.2

example (q : ℕ) (x : CompactDeRham e he Z q) :
    forgetForms c hc A (q+1) (compactBoundaryLinear P hc hd A D Q he Z h q x) =
      boundaryLinear P hc hd A D Q he Z h q (forgetForms e he Z q x) :=
  forget_boundary P hc hd A D Q he Z h q x
